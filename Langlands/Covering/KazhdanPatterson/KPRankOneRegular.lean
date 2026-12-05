import Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesHomProof

/-! # Regularity of generic unramified twists -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (IsUniformizingElement diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurent_eq_zero_of_eval_on_open)

attribute [local instance] trivialCoefficientAction

universe u

section Monomial

variable {r : ℕ}

/-- The Laurent monomial of a root at the `n`-th power. -/
private theorem prod_root_monomial (n : ℕ) (z : Fin r → ℂˣ) (i j : Fin r) :
    (∏ k : Fin r, ((z k ^ ((Pi.single i (n : ℤ) - Pi.single j (n : ℤ) : Fin r → ℤ) k) : ℂˣ) : ℂ)) =
      ((z i ^ n / z j ^ n : ℂˣ) : ℂ) := by
  classical
  simp only [Pi.sub_apply, zpow_sub, ← div_eq_mul_inv, Units.val_div_eq_div_val,
    Finset.prod_div_distrib]
  have h (i : Fin r) : (∏ k : Fin r, ((z k ^ (Pi.single i (n : ℤ) : Fin r → ℤ) k : ℂˣ) : ℂ)) =
      ((z i ^ n : ℂˣ) : ℂ) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · simp
  rw [h, h]

/-- A difference of two root monomials at the `n`-th power with distinct exponents and a nonzero
    first coefficient is a finite Laurent function which does not vanish identically. -/
theorem exists_root_monomial_sub_ne_zero {n : ℕ} {i j i' j' : Fin r}
    (hne : (Pi.single i (n : ℤ) - Pi.single j (n : ℤ) : Fin r → ℤ) ≠
      Pi.single i' (n : ℤ) - Pi.single j' (n : ℤ)) (a b : ℂ) (ha : a ≠ 0) :
    IsFiniteLaurentFunction (fun z : Fin r → ℂˣ => a * ((z i ^ n / z j ^ n : ℂˣ) : ℂ) -
        b * ((z i' ^ n / z j' ^ n : ℂˣ) : ℂ)) ∧
      ∃ z : Fin r → ℂˣ, a * ((z i ^ n / z j ^ n : ℂˣ) : ℂ) - b * ((z i' ^ n / z j' ^ n : ℂˣ) : ℂ) ≠ 0 := by
  classical
  set p : AddMonoidAlgebra ℂ (Fin r → ℤ) :=
    AddMonoidAlgebra.single (Pi.single i (n : ℤ) - Pi.single j (n : ℤ)) a -
      AddMonoidAlgebra.single (Pi.single i' (n : ℤ) - Pi.single j' (n : ℤ)) b with hp
  have heval (z : Fin r → ℂˣ) : finiteLaurentEvaluation z p =
      a * ((z i ^ n / z j ^ n : ℂˣ) : ℂ) - b * ((z i' ^ n / z j' ^ n : ℂˣ) : ℂ) := by
    rw [hp, map_sub, Plancherel.finiteLaurentEvaluation_single,
      Plancherel.finiteLaurentEvaluation_single, prod_root_monomial, prod_root_monomial]
  refine ⟨⟨p, fun z => (heval z).symm⟩, ?_⟩
  by_contra h
  push Not at h
  have hp0 : p = 0 := finiteLaurent_eq_zero_of_eval_on_open p isOpen_univ Set.univ_nonempty
    (fun z _ => (heval z).trans (h z))
  have hcoef := congrArg (fun q : AddMonoidAlgebra ℂ (Fin r → ℤ) =>
    q.coeff (Pi.single i (n : ℤ) - Pi.single j (n : ℤ))) hp0
  simp only [hp, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_zero, Finsupp.sub_apply, Finsupp.single_apply, Ne.symm hne,
    ↓reduceIte, sub_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoef
  exact ha hcoef

end Monomial

section Regular

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

/-- The root monomial test for a permutation `w` at a position `i` moved by `w⁻¹`, with the root
    `(i, w⁻¹ i)`: if the twisted central character is fixed by `w`, the two root values at the
    uniformizer agree. -/
private def rootTest (X : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin (s + 1)))
    (i : Fin (s + 1)) (z : Fin (s + 1) → ℂˣ) : ℂ :=
  (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter i (w.symm i) ϖ : ℂ) *
      ((z i ^ n / z (w.symm i) ^ n : ℂˣ) : ℂ) -
    (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter (w.symm i) (w.symm (w.symm i)) ϖ : ℂ) *
      ((z (w.symm i) ^ n / z (w.symm (w.symm i)) ^ n : ℂˣ) : ℂ)

private theorem rootTest_spec (hn₀ : n ≠ 0) (X : KPPrincipalSeriesCharacter σ D ε)
    (w : Equiv.Perm (Fin (s + 1))) (i : Fin (s + 1)) (hi : w.symm i ≠ i) :
    IsFiniteLaurentFunction (rootTest (ϖ := ϖ) H c hA hσ X w i) ∧
      ∃ z, rootTest (ϖ := ϖ) H c hA hσ X w i z ≠ 0 := by
  classical
  refine exists_root_monomial_sub_ne_zero ?_ _ _ (Units.ne_zero _)
  intro he
  have h := congrFun he i
  simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne' hi, Pi.single_apply] at h
  split_ifs at h with h₁ <;> omega

include H c hA hσ in
/-- For parameters in an open dense set the twisted central character is regular. -/
theorem exists_isOpen_dense_isKPRegular (hn₀ : n ≠ 0) (X : KPPrincipalSeriesCharacter σ D ε) :
    ∃ U : Set (Fin (s + 1) → ℂˣ), IsOpen U ∧ Dense U ∧ ∀ z ∈ U,
      IsKPRegular σ (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter := by
  classical
  let S : Equiv.Perm (Fin (s + 1)) × Fin (s + 1) → Set (Fin (s + 1) → ℂˣ) := fun p =>
    {z | p.1.symm p.2 = p.2 ∨ rootTest (ϖ := ϖ) H c hA hσ X p.1 p.2 z ≠ 0}
  have hS : ∀ p, IsOpen (S p) ∧ Dense (S p) := by
    intro p
    by_cases hp : p.1.symm p.2 = p.2
    · have : S p = Set.univ := Set.eq_univ_of_forall fun z => Or.inl hp
      rw [this]
      exact ⟨isOpen_univ, dense_univ⟩
    · have : S p = {z | rootTest (ϖ := ϖ) H c hA hσ X p.1 p.2 z ≠ 0} := by
        ext z
        simp only [S, Set.mem_ofPred_eq, hp, false_or]
      rw [this]
      obtain ⟨hL, hne⟩ := rootTest_spec H c hA hσ hn₀ X p.1 p.2 hp
      exact hL.isOpen_dense_ne_zero hne
  refine ⟨⋂ p, S p, isOpen_iInter_of_finite fun p => (hS p).1,
    dense_iInter_of_isOpen (fun p => (hS p).1) (fun p => (hS p).2), ?_⟩
  intro z hz w g hg hw heq
  obtain ⟨i, hi⟩ : ∃ i, w.symm i ≠ i := by
    by_contra h
    push Not at h
    exact hw (Equiv.ext fun i => by simpa using (congrArg w (h i)).symm)
  have hzi := Set.mem_iInter.mp hz (w, i)
  rcases hzi with hfix | hne
  · exact hi hfix
  apply hne
  have h := congrArg (fun ω => (kpRootPowerCharacter σ H c n hA hσ ω i (w.symm i) ϖ : ℂ)) heq
  simp only [kpRootPowerCharacter_weylTwist σ H c n hA hσ hg,
    kpRootPowerCharacter_unramifiedTwist hϖ σ H c hA hσ, MonoidHom.mul_apply,
    Conductor.UnramifiedPrincipalSeries.character_uniformizer, Units.val_mul] at h
  unfold rootTest
  rw [← h]
  ring

end Regular

section Scalar

open CategoryTheory

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- Kazhdan–Patterson, Proposition I.2.2 (`kpPrincipalSeriesHom`) for endomorphisms: at an
    inducing datum with regular central character, every endomorphism of the genuine principal
    series is a scalar multiple of the identity. -/
theorem KPPrincipalSeriesIntertwiner.exists_eq_smul_id (P : KPPrincipalSeriesCharacter σ D ε)
    (hreg : IsKPRegular σ P.centralCharacter) (T : KPPrincipalSeriesIntertwiner hn P P) :
    ∃ c : ℂ, T = c • Representation.IntertwiningMap.id _ := by
  let : TopologicalSpace σ.Extension := D.topology
  have hrank := (kpPrincipalSeriesHom F (s + 1) n σ D hn ε P.subgroup P.maximal P.character
    P.character P.continuous_character P.continuous_character P.coefficient P.coefficient hreg).1
  obtain ⟨v₀, hv₀⟩ := rank_le_one_iff.mp hrank
  obtain ⟨r₁, hr₁⟩ := hv₀ (𝟙 _)
  obtain ⟨r₂, hr₂⟩ := hv₀ (SmoothRep.ofHom T)
  have hid : (𝟙 (P.principalSeries hn).obj) ≠ 0 := by
    intro h
    obtain ⟨f, y, hf⟩ := P.exists_scalarValue_ne_zero hn
    apply hf
    have hf0 : f = 0 := congrArg (fun φ : (P.principalSeries hn).obj ⟶ (P.principalSeries hn).obj =>
      SmoothRep.hom φ f) h
    rw [hf0]
    rfl
  have hr₁0 : r₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hr₁
    exact hid hr₁.symm
  refine ⟨r₂ / r₁, ?_⟩
  have hr₁' : r₁ • v₀ = 𝟙 (P.principalSeries hn).obj := hr₁
  have hr₂' : r₂ • v₀ = SmoothRep.ofHom T := hr₂
  have key : (r₂ / r₁) • (r₁ • v₀) = r₂ • v₀ := by
    rw [smul_smul, div_mul_cancel₀ _ hr₁0]
  have hT : SmoothRep.ofHom T = (r₂ / r₁) • (𝟙 (P.principalSeries hn).obj) := by
    rw [← hr₂', ← hr₁']
    exact key.symm
  have h := congrArg SmoothRep.hom hT
  rw [SmoothRep.hom_ofHom] at h
  rw [h]
  rfl

end Scalar

section CanonicalScalar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} {hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ}
  {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v}
  {μF : @MeasureTheory.Measure F (borel F)}
  (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
  (hex : KPRegularizedFamiliesExist (D := D) (ε := ε) hϖ hn H c hA hσ μF)

/-- If `w₁ w₂ = 1` and the twist `X_z` has regular central character, the composite of the
    canonical maps of `g₂` and of `g₁` is multiplication by a constant on the scalar functions of
    `X_z`: the composite of the families is an endomorphism of the principal series of `X_z`
    (`KPPrincipalSeriesCharacter.weylTwist_eq_self_of_perm_eq_one`), hence a multiple of the
    identity. -/
theorem kpCanonicalScalarFamily_comp_eq_smul (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))
    (hw : w₁ * w₂ = 1) (z : Fin (s + 1) → ℂˣ)
    (hreg : IsKPRegular σ
      (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).centralCharacter) :
    ∃ a : ℂ, ∀ u : (letI := D.topology;
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj),
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z (w₂.symm i))
          (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
            ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u)) =
        a • (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u := by
  obtain ⟨μ₂, R₂, hμ₂, hR₂⟩ := hex.exists hμF X h₂
  obtain ⟨μ₁, R₁, hμ₁, hR₁⟩ := hex.exists hμF (X.weylTwist h₂) h₁
  have he := (KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).weylTwist_eq_self_of_perm_eq_one
    h₁₂ hw
  obtain ⟨a, ha⟩ := KPPrincipalSeriesIntertwiner.exists_eq_smul_id hn _ hreg
    (KPPrincipalSeriesIntertwiner.castTarget hn he
      (kpUnramifiedIntertwinerFamilyComp hϖ hn X h₁ h₂ h₁₂ R₁ R₂ z))
  refine ⟨a, fun u => ?_⟩
  rw [← scalarOp_eq_kpCanonicalScalarFamily hex X h₂ hμ₂ hR₂ z,
    ← scalarOp_eq_kpCanonicalScalarFamily hex (X.weylTwist h₂) h₁ hμ₁ hR₁]
  have hc := congrArg (fun T => KPPrincipalSeriesIntertwiner.scalarOp hn T
    ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u)) ha
  unfold kpUnramifiedIntertwinerFamilyComp at hc
  rw [KPPrincipalSeriesIntertwiner.scalarOp_castTarget, KPPrincipalSeriesIntertwiner.scalarOp_castTarget,
    KPPrincipalSeriesIntertwiner.scalarOp_comp, KPPrincipalSeriesIntertwiner.scalarOp_castTarget,
    KPPrincipalSeriesIntertwiner.scalarOp_smul,
    KPPrincipalSeriesIntertwiner.scalarOp_scalarValue hn (Representation.IntertwiningMap.id _) u] at hc
  exact hc

/-- The map of the composite family on scalar functions is the composite of the canonical maps. -/
theorem kpCanonicalScalarFamily_comp_eq_scalarValue (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))
    {μ₁ : @MeasureTheory.Measure (kpIntertwiningSubgroup σ D hn g₁) (kpIntertwiningBorel σ D hn g₁)}
    {μ₂ : @MeasureTheory.Measure (kpIntertwiningSubgroup σ D hn g₂) (kpIntertwiningBorel σ D hn g₂)}
    (hμ₁ : IsKPIntertwiningHaarMeasure σ D hn μF w₁ g₁ μ₁)
    (hμ₂ : IsKPIntertwiningHaarMeasure σ D hn μF w₂ g₂ μ₂)
    {R₁ : KPUnramifiedIntertwinerFamily hϖ hn (X.weylTwist h₂) h₁}
    {R₂ : KPUnramifiedIntertwinerFamily hϖ hn X h₂}
    (hR₁ : IsKPRegularizedIntegralFamily hϖ hn (X.weylTwist h₂) h₁ H c hA hσ μ₁ R₁)
    (hR₂ : IsKPRegularizedIntegralFamily hϖ hn X h₂ H c hA hσ μ₂ R₂) (z : Fin (s + 1) → ℂˣ)
    (u : letI := D.topology;
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj) :
    kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z (w₂.symm i))
        (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u)) =
      ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).weylTwist h₁₂).scalarValue
        hn (kpUnramifiedIntertwinerFamilyComp hϖ hn X h₁ h₂ h₁₂ R₁ R₂ z u) := by
  rw [← scalarOp_eq_kpCanonicalScalarFamily hex X h₂ hμ₂ hR₂ z,
    ← scalarOp_eq_kpCanonicalScalarFamily hex (X.weylTwist h₂) h₁ hμ₁ hR₁,
    ← KPPrincipalSeriesIntertwiner.scalarOp_scalarValue hn
      (kpUnramifiedIntertwinerFamilyComp hϖ hn X h₁ h₂ h₁₂ R₁ R₂ z) u]
  unfold kpUnramifiedIntertwinerFamilyComp
  rw [KPPrincipalSeriesIntertwiner.scalarOp_castTarget, KPPrincipalSeriesIntertwiner.scalarOp_comp,
    KPPrincipalSeriesIntertwiner.scalarOp_castTarget]

/-- Laurent extension of the cleared cocycle relation: both sides are finite Laurent functions of
    the parameters on unramified sections, so the relation holds at all parameters once it holds
    on a nonempty open set. -/
theorem KPCanonicalCocycleAt.of_eqOn_open (m : ℝ) (X : KPPrincipalSeriesCharacter σ D ε)
    {w₁ w₂ : Equiv.Perm (Fin (s + 1))} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation (s + 1) F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation (s + 1) F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation (s + 1) F (w₁ * w₂))
    {U : Set (Fin (s + 1) → ℂˣ)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ z ∈ U, ∀ u : (letI := D.topology;
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).principalSeries hn).obj),
      (kpIntertwiningNormalizingDenominator ϖ w₁
          (kpUnramifiedRootCharacters hϖ (X.weylTwist h₂) H c hA hσ (fun i => z (w₂.symm i))) *
        kpIntertwiningNormalizingDenominator ϖ w₂ (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
        kpIntertwiningNormalizationScale hn X H c hA hσ m (w₁ * w₂)) •
          kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₁₂ z
            ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u) =
      (kpIntertwiningNormalizingDenominator ϖ (w₁ * w₂) (kpUnramifiedRootCharacters hϖ X H c hA hσ z) *
        kpIntertwiningNormalizationScale hn (X.weylTwist h₂) H c hA hσ m w₁ *
        kpIntertwiningNormalizationScale hn X H c hA hσ m w₂) •
          kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z (w₂.symm i))
            (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z
              ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z).scalarValue hn u))) :
    KPCanonicalCocycleAt hμF hex m X h₁ h₂ h₁₂ := by
  obtain ⟨μ₂, R₂, hμ₂, hR₂⟩ := hex.exists hμF X h₂
  obtain ⟨μ₁, R₁, hμ₁, hR₁⟩ := hex.exists hμF (X.weylTwist h₂) h₁
  obtain ⟨μ₁₂, R₁₂, hμ₁₂, hR₁₂⟩ := hex.exists hμF X h₁₂
  have hdQ := IsFiniteLaurentFunction.comp_perm w₂.symm
    (isFiniteLaurentFunction_kpIntertwiningNormalizingDenominator hϖ H c hA hσ (X.weylTwist h₂) w₁)
  have hdX := isFiniteLaurentFunction_kpIntertwiningNormalizingDenominator hϖ H c hA hσ X w₂
  have hdX₁₂ := isFiniteLaurentFunction_kpIntertwiningNormalizingDenominator hϖ H c hA hσ X (w₁ * w₂)
  intro z u
  obtain ⟨f, hf⟩ := (X.unramifiedSectionEquiv hϖ hn z).surjective u
  rw [← hf]
  funext x
  -- the two sides as functions of the parameters, in the form of the hypothesis
  have hL₁ : IsFiniteLaurentFunction (fun z' =>
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₁₂ z'
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z' f)) x) := by
    have he : (fun z' => kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₁₂ z'
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').scalarValue hn
          (X.unramifiedSectionEquiv hϖ hn z' f)) x) = (fun z' =>
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').weylTwist h₁₂).scalarValue
          hn (R₁₂ z' (X.unramifiedSectionEquiv hϖ hn z' f)) x) := by
      funext z'
      rw [kpCanonicalScalarFamily_scalarValue hex X h₁₂ hμ₁₂ hR₁₂]
    rw [he]
    exact hR₁₂.isKPLaurentIntertwinerFamily hϖ hn X H c hA hσ f x
  have hL₂ : IsFiniteLaurentFunction (fun z' =>
      kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z' (w₂.symm i))
        (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z'
          ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').scalarValue hn
            (X.unramifiedSectionEquiv hϖ hn z' f))) x) := by
    have he : (fun z' =>
        kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex (X.weylTwist h₂) h₁ (fun i => z' (w₂.symm i))
          (kpCanonicalScalarFamily hϖ hn H c hA hσ μF hμF hex X h₂ z'
            ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').scalarValue hn
              (X.unramifiedSectionEquiv hϖ hn z' f))) x) = (fun z' =>
        ((KPPrincipalSeriesCharacter.unramifiedTwist (σ := σ) (D := D) hϖ X z').weylTwist h₁₂).scalarValue
          hn (kpUnramifiedIntertwinerFamilyComp hϖ hn X h₁ h₂ h₁₂ R₁ R₂ z'
            (X.unramifiedSectionEquiv hϖ hn z' f)) x) := by
      funext z'
      rw [kpCanonicalScalarFamily_comp_eq_scalarValue hμF hex X h₁ h₂ h₁₂ hμ₁ hμ₂ hR₁ hR₂]
    rw [he]
    exact isKPLaurentIntertwinerFamily_kpUnramifiedIntertwinerFamilyComp hϖ hn X h₁ h₂ h₁₂
      (hR₁.isKPLaurentIntertwinerFamily hϖ hn _ H c hA hσ)
      (hR₂.isKPLaurentIntertwinerFamily hϖ hn X H c hA hσ) f x
  have key := IsFiniteLaurentFunction.eq_of_eqOn_open
    (((hdQ.mul hdX).mul (IsFiniteLaurentFunction.const
      (kpIntertwiningNormalizationScale hn X H c hA hσ m (w₁ * w₂)))).mul hL₁)
    (((hdX₁₂.mul (IsFiniteLaurentFunction.const
      (kpIntertwiningNormalizationScale hn (X.weylTwist h₂) H c hA hσ m w₁))).mul
      (IsFiniteLaurentFunction.const (kpIntertwiningNormalizationScale hn X H c hA hσ m w₂))).mul hL₂)
    hU hne (fun z' hz' => congrFun (h z' hz' (X.unramifiedSectionEquiv hϖ hn z' f)) x)
  exact congrFun key z

end CanonicalScalar

section RankOneFactors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An adjacent transposition inverts exactly the root `(k, k')`. -/
theorem permutationInversions_simpleReflection_eq_singleton {r : ℕ} {k k' : Fin r}
    (hk : k.val + 1 = k'.val) :
    GeneralLinear.permutationInversions r (GeneralLinear.simpleReflection k k') = {(k, k')} := by
  have hcard : (GeneralLinear.permutationInversions r (GeneralLinear.simpleReflection k k')).card = 1 := by
    rw [← GeneralLinear.permutationInversionCount_eq_card_permutationInversions,
      GeneralLinear.permutationInversionCount_simpleReflection hk]
  have hmem : (k, k') ∈ GeneralLinear.permutationInversions r (GeneralLinear.simpleReflection k k') := by
    rw [GeneralLinear.mem_permutationInversions_iff]
    have hkk : k < k' := by rw [Fin.lt_def]; omega
    refine ⟨hkk, ?_⟩
    simp only [GeneralLinear.simpleReflection, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hkk
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  rw [ha] at hmem ⊢
  rw [Finset.mem_singleton.mp hmem]

/-- The conductor scale of the inverse character is that of the character: both are trivial on
    the same principal-unit levels. -/
theorem kpIntertwiningConductorScale_inv (n : ℕ) (m : ℝ) (χ : Fˣ →* ℂˣ) (hχ : Continuous χ)
    (hχ' : Continuous χ⁻¹) :
    kpIntertwiningConductorScale (F := F) n m χ⁻¹ hχ' = kpIntertwiningConductorScale n m χ hχ := by
  let T := LocalFieldData.ofInstances F
  have htriv (k : ℕ) : T.MultiplicativeTrivialAt ⟨χ⁻¹, hχ'⟩ k ↔ T.MultiplicativeTrivialAt ⟨χ, hχ⟩ k := by
    constructor
    · intro h u hu
      have := h u hu
      exact inv_eq_one.mp this
    · intro h u hu
      exact inv_eq_one.mpr (h u hu)
  have hcond : T.multiplicativeConductor ⟨χ⁻¹, hχ'⟩ = T.multiplicativeConductor ⟨χ, hχ⟩ := by
    apply le_antisymm
    · exact (T.multiplicativeTrivialAt_iff_conductor_le _ _).mp
        ((htriv _).mpr (T.multiplicativeConductor_spec _))
    · exact (T.multiplicativeTrivialAt_iff_conductor_le _ _).mp
        ((htriv _).mp (T.multiplicativeConductor_spec _))
  unfold kpIntertwiningConductorScale
  simp only []
  rw [hcond]

end RankOneFactors

section RankOneFactorsAt

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  {k k' : Fin (s + 1)} (hk : k.val + 1 = k'.val)

include hk in
/-- The normalizing denominator of a simple reflection is the single reciprocal Euler factor of
    its root. -/
theorem kpIntertwiningNormalizingDenominator_simpleReflection
    (χ : Fin (s + 1) → Fin (s + 1) → Fˣ →* ℂˣ) :
    kpIntertwiningNormalizingDenominator ϖ (GeneralLinear.simpleReflection k k') χ =
      kpInverseTateFactor ϖ (kpAbsoluteValueCharacter F * χ k k') := by
  rw [kpIntertwiningNormalizingDenominator, kpIntertwiningRegularizingFactor,
    permutationInversions_simpleReflection_eq_singleton hk, Finset.prod_singleton]

include hk in
/-- The normalization scale of a simple reflection is the conductor scale of its root
    character. -/
theorem kpIntertwiningNormalizationScale_simpleReflection (X : KPPrincipalSeriesCharacter σ D ε)
    (m : ℝ) (hχ : Continuous (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter k k')) :
    kpIntertwiningNormalizationScale hn X H c hA hσ m (GeneralLinear.simpleReflection k k') =
      (kpIntertwiningConductorScale n m (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter k k')
        hχ : ℂ) := by
  rw [kpIntertwiningNormalizationScale, permutationInversions_simpleReflection_eq_singleton hk,
    Finset.prod_singleton]

/-- The root character of the Weyl pullback along a lift of the simple reflection, at the root
    of the reflection and the transported parameters, is the inverse of that of the datum. -/
theorem kpUnramifiedRootCharacters_weylTwist_simpleReflection (X : KPPrincipalSeriesCharacter σ D ε)
    {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k'))
    (z : Fin (s + 1) → ℂˣ) :
    kpUnramifiedRootCharacters hϖ (X.weylTwist hg) H c hA hσ
        (fun i => z ((GeneralLinear.simpleReflection k k').symm i)) k k' =
      (kpUnramifiedRootCharacters hϖ X H c hA hσ z k k')⁻¹ := by
  rw [kpUnramifiedRootCharacters_weylTwist_apply hϖ X H c hA hσ hg]
  have h1 : (GeneralLinear.simpleReflection k k').symm k = k' := by
    simp [GeneralLinear.simpleReflection, Equiv.swap_apply_left]
  have h2 : (GeneralLinear.simpleReflection k k').symm k' = k := by
    simp [GeneralLinear.simpleReflection, Equiv.swap_apply_right]
  rw [h1, h2]
  exact kpRootPowerCharacter_swap σ H c n hA hσ _ k k'

include hk in
/-- The Weyl pullback along a lift of the simple reflection has the same normalization scale for
    the reflection: its root character is the inverse one, with the same conductor. -/
theorem kpIntertwiningNormalizationScale_weylTwist_simpleReflection
    (X : KPPrincipalSeriesCharacter σ D ε) (m : ℝ) {g : σ.Extension}
    (hg : projection σ g = GeneralLinear.permutation (s + 1) F (GeneralLinear.simpleReflection k k')) :
    kpIntertwiningNormalizationScale hn (X.weylTwist hg) H c hA hσ m
        (GeneralLinear.simpleReflection k k') =
      kpIntertwiningNormalizationScale hn X H c hA hσ m (GeneralLinear.simpleReflection k k') := by
  rw [kpIntertwiningNormalizationScale, kpIntertwiningNormalizationScale,
    permutationInversions_simpleReflection_eq_singleton hk, Finset.prod_singleton, Finset.prod_singleton]
  dsimp only
  have hχ : kpRootPowerCharacter σ H c n hA hσ (X.weylTwist hg).centralCharacter k k' =
      (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter k k')⁻¹ := by
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist, kpRootPowerCharacter_weylTwist]
    have h1 : (GeneralLinear.simpleReflection k k').symm k = k' := by
      simp [GeneralLinear.simpleReflection, Equiv.swap_apply_left]
    have h2 : (GeneralLinear.simpleReflection k k').symm k' = k := by
      simp [GeneralLinear.simpleReflection, Equiv.swap_apply_right]
    rw [h1, h2]
    exact kpRootPowerCharacter_swap σ H c n hA hσ _ k k'
  congr 1
  generalize_proofs p₁ p₂
  have hcongr : ∀ (χ₁ χ₂ : Fˣ →* ℂˣ) (_ : χ₁ = χ₂) (h₁ : Continuous χ₁) (h₂ : Continuous χ₂),
      kpIntertwiningConductorScale n m χ₁ h₁ = kpIntertwiningConductorScale n m χ₂ h₂ := by
    intro χ₁ χ₂ he h₁ h₂
    subst he
    rfl
  have p₃ : Continuous (kpRootPowerCharacter σ H c n hA hσ X.centralCharacter k k')⁻¹ := by
    have h := p₁
    rw [hχ] at h
    exact h
  exact (hcongr _ _ hχ p₁ p₃).trans (kpIntertwiningConductorScale_inv n m _ p₂ p₃)

end RankOneFactorsAt

end Langlands.KazhdanPatterson

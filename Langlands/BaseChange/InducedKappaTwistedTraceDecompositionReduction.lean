import Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement
import Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement
import Langlands.BaseChange.TwistedCharacter.CharacterTwistMultiplicityOne
import Langlands.BaseChange.PseudoCoefficient
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.AllField.Representation.Classification.IrreducibleProductFiniteLengthProof
import Langlands.Representation.Smooth.Schur.Proof

/-!
# Reduction of the induced `κ`-twisted trace decomposition to multiplicity one

`InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement` states that
`InducedKappaStableMultiplicityOneStatement` implies
`InducedKappaTwistedTraceDecompositionStatement`, and
`inducedKappaTwistedTraceDecompositionFromMultiplicityOne` proves it. The induced operator `A`
of `κ`-intertwiners of irreducible blocks is bijective. If `ρ₀` is a constituent of `i(π)` of
multiplicity one with a `κ`-intertwiner, `tr(i(π)(φ) ∘ A)` is the twisted trace of a copy of
`ρ₀` with a nonzero `κ`-intertwiner plus a combination of the twisted traces of chosen
representatives of the other `κ`-stable constituents; Schur's lemma makes every
`κ`-intertwiner of an irreducible admissible
representation a multiple of a fixed one, and the uniqueness of Haar measure makes the
coefficients independent of the measure. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear CategoryTheory
open SmoothRep SmoothRep.IrreducibleGrothendieckProof

universe u uV uG z

section Schur

variable {G : Type uG} [Group G] [TopologicalSpace G] {V : Type z} [AddCommGroup V] [Module ℂ V]

/-- On an irreducible admissible representation, a `χ`-twisted endomorphism is a multiple of any
nonzero one: `A₁⁻¹ ∘ A` commutes with the action, so Schur's lemma applies. -/
theorem exists_eq_smul_of_character_twisted (ρ : Representation ℂ G V) (hρa : IsAdmissible ρ)
    (hρi : ρ.IsIrreducible) (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (A₁ A : Module.End ℂ V)
    (hA₁0 : A₁ ≠ 0) (hA₁ : ∀ g, ρ g ∘ₗ A₁ = χ g • (A₁ ∘ₗ ρ g))
    (hA : ∀ g, ρ g ∘ₗ A = χ g • (A ∘ₗ ρ g)) : ∃ s : ℂ, A = s • A₁ := by
  have : ρ.IsIrreducible := hρi
  let e : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective A₁ (bijective_of_character_twisted χ hχ A₁ hA₁0 hA₁)
  have he : ∀ g x, ρ g (e x) = χ g • e (ρ g x) := fun g x => LinearMap.congr_fun (hA₁ g) x
  have hAp : ∀ g x, A (ρ g x) = (χ g)⁻¹ • ρ g (A x) := fun g x => by
    have h := LinearMap.congr_fun (hA g) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [h, smul_smul, inv_mul_cancel₀ (hχ g), one_smul]
  have hes : ∀ g y, e.symm (ρ g y) = χ g • ρ g (e.symm y) := fun g y => by
    rw [character_twisted_symm χ hχ e he g y, smul_smul, mul_inv_cancel₀ (hχ g), one_smul]
  let Φ : ρ.IntertwiningMap ρ :=
    (e.symm.toLinearMap ∘ₗ A).intertwiningMap_of_isIntertwiningMap _ _ (fun g x => by
      change e.symm (A (ρ g x)) = ρ g (e.symm (A x))
      rw [hAp, map_smul, hes, smul_smul, inv_mul_cancel₀ (hχ g), one_smul])
  obtain ⟨s, hs, -⟩ := admissibleSchur_scalarEndomorphism ρ hρa hρi Φ
  refine ⟨s, LinearMap.ext fun x => ?_⟩
  have h := congrArg (fun f : ρ.IntertwiningMap ρ => e (f x)) hs
  change e (e.symm (A x)) = e (s • x) at h
  rw [LinearEquiv.apply_symm_apply, map_smul] at h
  exact h

end Schur

section Bijective

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The induced operators of `κ₁` and `κ₂` with `κ₁ κ₂ = 1`, for block operators with
`A₁ ∘ A₂ = 1`, compose to the identity. -/
theorem inducedKappaIntertwiner_apply_inducedKappaIntertwiner (κ₁ κ₂ : Fˣ →* Circle)
    (hκ₁ : Continuous κ₁) (hκ₂ : Continuous κ₂) (hκ : ∀ z, κ₁ z * κ₂ z = 1)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A₁ A₂ : ∀ i, Module.End ℂ (V i)) (hA₁ : ∀ i, IsKappaIntertwiner κ₁ (π i) (A₁ i))
    (hA₂ : ∀ i, IsKappaIntertwiner κ₂ (π i) (A₂ i)) (hA : ∀ i, A₁ i ∘ₗ A₂ i = LinearMap.id)
    (f : Induction.SmoothFunctions (B.parabolic F)
      (twist ((LocalFieldData.ofInstances F).parabolicHalfModulus B)
        ((B.blockTensor π).comp (B.leviProjection F)))) :
    inducedKappaIntertwiner B κ₁ hκ₁ π A₁ hA₁ (inducedKappaIntertwiner B κ₂ hκ₂ π A₂ hA₂ f) =
      f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval (B.parabolic F) _ (inducedKappaIntertwiner B κ₁ hκ₁ π A₁ hA₁
      (inducedKappaIntertwiner B κ₂ hκ₂ π A₂ hA₂ f)) x = Induction.eval (B.parabolic F) _ f x
  rw [eval_inducedKappaIntertwiner, eval_inducedKappaIntertwiner, map_smul, smul_smul,
    ← Circle.coe_mul, hκ, Circle.coe_one, one_smul]
  change PiTensorProduct.map A₁ (PiTensorProduct.map A₂ _) = _
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  simp only [hA, PiTensorProduct.map_id, LinearMap.id_apply]

/-- For `κ`-intertwiners of irreducible blocks the induced operator is bijective; its inverse is
the induced operator of `κ⁻¹` and the inverses of the block operators. -/
theorem inducedKappaIntertwiner_bijective (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))
    (hπ : ∀ i, (π i).IsIrreducible) :
    Function.Bijective (inducedKappaIntertwiner B κ hκ π A hA) := by
  have hb : ∀ i, Function.Bijective (A i) := fun i => by
    have := hπ i
    exact bijective_of_character_twisted (fun g => ((κ (determinant g) : Circle) : ℂ))
      (fun g => Circle.coe_ne_zero _) (A i) (hA i).1 (hA i).2
  let e : ∀ i, V i ≃ₗ[ℂ] V i := fun i => LinearEquiv.ofBijective (A i) (hb i)
  let A' : ∀ i, Module.End ℂ (V i) := fun i => (e i).symm.toLinearMap
  have hκ' : Continuous (κ⁻¹ : Fˣ →* Circle) := hκ.inv
  have hA' : ∀ i, IsKappaIntertwiner κ⁻¹ (π i) (A' i) := fun i => by
    refine ⟨fun h0 => (hA i).1 (LinearMap.ext fun v => ?_), fun g => LinearMap.ext fun v => ?_⟩
    · have h1 : (e i).symm (A i v) = 0 := LinearMap.congr_fun h0 (A i v)
      have h2 : (e i).symm (A i v) = v := (e i).symm_apply_apply v
      rw [h1] at h2
      rw [← h2, map_zero, LinearMap.zero_apply]
    · have h := character_twisted_symm (ρ := π i) (fun g => ((κ (determinant g) : Circle) : ℂ))
        (fun g => Circle.coe_ne_zero _) (e i) (fun g x => LinearMap.congr_fun ((hA i).2 g) x) g v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, MonoidHom.inv_apply, Circle.coe_inv]
      exact h
  have hκκ : ∀ z, κ z * κ⁻¹ z = 1 := fun z => by rw [MonoidHom.inv_apply, mul_inv_cancel]
  have hκκ' : ∀ z, κ⁻¹ z * κ z = 1 := fun z => by rw [MonoidHom.inv_apply, inv_mul_cancel]
  have hAA' : ∀ i, A i ∘ₗ A' i = LinearMap.id := fun i =>
    LinearMap.ext fun v => (e i).apply_symm_apply v
  have hA'A : ∀ i, A' i ∘ₗ A i = LinearMap.id := fun i =>
    LinearMap.ext fun v => (e i).symm_apply_apply v
  refine ⟨fun f₁ f₂ h => ?_, fun f => ⟨inducedKappaIntertwiner B κ⁻¹ hκ' π A' hA' f,
    inducedKappaIntertwiner_apply_inducedKappaIntertwiner B κ κ⁻¹ hκ hκ' hκκ π A A' hA hA'
      hAA' f⟩⟩
  rw [← inducedKappaIntertwiner_apply_inducedKappaIntertwiner B κ⁻¹ κ hκ' hκ hκκ' π A' A hA' hA
    hA'A f₁, h, inducedKappaIntertwiner_apply_inducedKappaIntertwiner B κ⁻¹ κ hκ' hκ hκκ' π A' A
    hA' hA hA'A f₂]

end Bijective

section Reduction

/-- The existence of a `κ`-stable irreducible constituent of multiplicity one in the normalized
product induction of `κ`-stable irreducible representations implies the decomposition of the
induced `κ`-twisted trace into irreducible `κ`-twisted traces with a nonzero coefficient. -/
def InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement : Prop :=
  InducedKappaStableMultiplicityOneStatement.{u, uV} →
    InducedKappaTwistedTraceDecompositionStatement.{u, uV}

/-- Proof of `InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement`. The induced
operator is a bijective `κ ∘ det`-twisted endomorphism of the finite-length `i(π)`. The
multiplicity-one constituent `ρ₀` splits off with coefficient `1`
(`twistedDistribution_sub_mem_of_multiplicityOne`); the rest lies in the span of the twisted
traces of chosen representatives of the other `κ`-stable constituents, by Schur's lemma. The
coefficients do not depend on the Haar measure, by uniqueness of Haar measure. -/
theorem inducedKappaTwistedTraceDecompositionFromMultiplicityOne :
    InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement.{u, uV} := by
  intro hmo F _ _ _ _ n hn B κ hκ V _ _ π hπ A hA hirr
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have : IsTopologicalGroup (GeneralLinear n F) :=
    (LocalFieldData.ofInstances F).generalLinearTopologicalGroup n
  classical
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  -- The bundled blocks and the induced representation.
  let πs : ∀ a, SmoothRep.{0, u, uV} ℂ (GeneralLinear (B.size a) F) :=
    fun a => SmoothRep.of (π a) (hπ a).1
  let X : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F) :=
    ((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj πs
  have hXadm : X.IsAdmissible := isAdmissible_normalizedProductInduced B π hπ
  have hXfin : X.HasFiniteLength :=
    AllField.Classification.irreducibleProductFiniteLength.{u, uV} F
      (LocalFieldData.ofInstances F) n hn B πs hirr
  obtain ⟨ρ₀, A₀, hρ₀, hA₀, hm⟩ :=
    hmo F n hn B κ hκ πs hirr (fun a => hπ a) (fun a => ⟨A a, hA a⟩)
  -- The induced operator as a twisted endomorphism of `X`.
  let χ : GeneralLinear n F → ℂ := fun g => ((κ (determinant g) : Circle) : ℂ)
  have hχ : ∀ g, χ g ≠ 0 := fun g => Circle.coe_ne_zero _
  let T : Module.End ℂ X := inducedKappaIntertwiner B κ hκ π A hA
  have hT : ∀ g, X.representation g ∘ₗ T = χ g • (T ∘ₗ X.representation g) :=
    inducedKappaIntertwiner_comp B κ hκ π A hA
  have hTb : Function.Bijective T := inducedKappaIntertwiner_bijective B κ hκ π A hA hirr
  obtain ⟨D, hD, AD, ⟨eD⟩, hAD0, hADχ, hmem⟩ :=
    twistedDistribution_sub_mem_of_multiplicityOne X hXadm hXfin χ hχ T hTb hT ρ₀ hρ₀ A₀ hA₀.1
      hA₀.2 (hm hXfin)
  have hDirr : D.IsIrreducible := isIrreducible_of_iso eD.symm hρ₀
  -- Representatives of the other `κ`-stable constituents.
  let P : SmoothRep.IrreducibleIsoClass.{0, u, max u uV} ℂ (GeneralLinear n F) → Prop := fun c =>
    ∃ (τ : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F)) (hτ : τ.IsIrreducible),
      SmoothRep.irreducibleIsoClass τ hτ = c ∧ τ.IsAdmissible ∧ IsEmpty (τ ≅ ρ₀) ∧
      ∃ Aτ : Module.End ℂ τ, IsKappaIntertwiner κ τ.representation Aτ
  let S := (compositionFactors ⟨X, hXfin⟩).support.filter P
  let ι := {c // c ∈ S}
  have hP : ∀ c : ι, P c.1 := fun c => (Finset.mem_filter.mp c.2).2
  choose τ hτirr hτc hτadm hτne Aτ hAτ using hP
  obtain ⟨μ₀, hμ₀haar⟩ : ∃ μ₀ : Measure (GeneralLinear n F), μ₀.IsHaarMeasure :=
    ⟨Measure.haar, inferInstance⟩
  let L : Submodule ℂ (Distribution (GeneralLinear n F)) := Submodule.span ℂ
    (Set.range fun c : ι => twistedDistribution μ₀ (τ c).representation (hτadm c) (Aτ c))
  have hspan : ∀ (D' : SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F))
      (hD' : D'.IsAdmissible), D'.IsIrreducible → IsSubquotient D' X → IsEmpty (D' ≅ ρ₀) →
      ∀ A' : Module.End ℂ D', (∀ g, D'.representation g ∘ₗ A' = χ g • (A' ∘ₗ D'.representation g)) →
        twistedDistribution μ₀ D'.representation hD' A' ∈ L := by
    intro D' hD' hD'irr hD'X hD'ne A' hA'
    by_cases hA'0 : A' = 0
    · have h0 := twistedDistribution_smul μ₀ D'.representation hD' (0 : ℂ) A'
      simp only [zero_smul] at h0
      rw [hA'0, h0]
      exact L.zero_mem
    have hcS : SmoothRep.irreducibleIsoClass D' hD'irr ∈ S := by
      refine Finset.mem_filter.mpr ⟨?_, D', hD'irr, rfl, hD', hD'ne, A', hA'0, hA'⟩
      rw [Finsupp.mem_support_iff, compositionFactors_apply _ D' hD'irr]
      have hpos := (compositionMultiplicity_pos_iff_isSubquotient ⟨X, hXfin⟩ D' hD'irr).mpr hD'X
      exact_mod_cast hpos.ne'
    let c : ι := ⟨_, hcS⟩
    obtain ⟨e⟩ :=
      (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv hD'irr (hτirr c)).mp (hτc c).symm
    let A'' : Module.End ℂ (τ c) :=
      e.toLinearEquiv.toLinearMap ∘ₗ A' ∘ₗ e.toLinearEquiv.symm.toLinearMap
    have heq : ∀ g v, e.toLinearEquiv (D'.representation g v) =
        (τ c).representation g (e.toLinearEquiv v) := fun g v =>
      e.toIntertwiningMap.isIntertwining _ _ g v
    have hesymm : ∀ g w, e.toLinearEquiv.symm ((τ c).representation g w) =
        D'.representation g (e.toLinearEquiv.symm w) := fun g w => by
      apply e.toLinearEquiv.injective
      rw [heq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have htr : twistedDistribution μ₀ D'.representation hD' A' =
        twistedDistribution μ₀ (τ c).representation (hτadm c) A'' :=
      twistedDistribution_eq_of_equivariant μ₀ _ hD' _ (hτadm c) A' A'' e.toLinearEquiv heq
        (fun v => by
          change e.toLinearEquiv (A' v) =
            e.toLinearEquiv (A' (e.toLinearEquiv.symm (e.toLinearEquiv v)))
          rw [LinearEquiv.symm_apply_apply])
    have hA'' : ∀ g, (τ c).representation g ∘ₗ A'' = χ g • (A'' ∘ₗ (τ c).representation g) :=
      fun g => LinearMap.ext fun w => by
        change (τ c).representation g (e.toLinearEquiv (A' (e.toLinearEquiv.symm w))) =
          χ g • e.toLinearEquiv (A' (e.toLinearEquiv.symm ((τ c).representation g w)))
        have h := LinearMap.congr_fun (hA' g) (e.toLinearEquiv.symm w)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
        rw [← heq, hesymm, h, map_smul]
    obtain ⟨s, hs⟩ := exists_eq_smul_of_character_twisted (τ c).representation (hτadm c)
      (hτirr c) χ hχ (Aτ c) A'' (hAτ c).1 (hAτ c).2 hA''
    rw [htr, hs, twistedDistribution_smul μ₀ (τ c).representation (hτadm c) s (Aτ c)]
    exact L.smul_mem s (Submodule.subset_span ⟨c, rfl⟩)
  have hdec := hmem μ₀ L hspan
  obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hdec
  -- The family indexed by `Option ι`: `none` is the copy of `ρ₀`.
  let R : Option ι → SmoothRep.{0, u, max u uV} ℂ (GeneralLinear n F) := fun o => o.elim D τ
  let AR : ∀ o, Module.End ℂ (R o) := fun o => match o with
    | none => AD
    | some c => Aτ c
  have hRadm : ∀ o, (R o).IsAdmissible := fun o => match o with
    | none => hD
    | some c => hτadm c
  have hRirr : ∀ o, (R o).IsIrreducible := fun o => match o with
    | none => hDirr
    | some c => hτirr c
  have hRA : ∀ o, IsKappaIntertwiner κ (R o).representation (AR o) := fun o => match o with
    | none => ⟨hAD0, hADχ⟩
    | some c => hAτ c
  let cR : Option ι → ℂ := fun o => o.elim 1 coef
  have hRinj : ∀ o₁ o₂, Nonempty ((R o₁).representation.Equiv (R o₂).representation) →
      o₁ = o₂ := by
    rintro (_ | c₁) (_ | c₂) ⟨f⟩
    · rfl
    · exact ((hτne c₂).false ((mkIso f).symm ≪≫ eD)).elim
    · exact ((hτne c₁).false (mkIso f ≪≫ eD)).elim
    · congr 1
      apply Subtype.ext
      rw [← hτc c₁, ← hτc c₂]
      exact (SmoothRep.irreducibleIsoClass_eq_iff_nonempty_equiv (hτirr c₁) (hτirr c₂)).mpr ⟨f⟩
  -- The identity at `μ₀`.
  have hμ₀ : ∀ φ : SchwartzBruhat (GeneralLinear n F),
      twistedDistribution μ₀ ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
          (isAdmissible_normalizedProductInduced B π hπ) (inducedKappaIntertwiner B κ hκ π A hA)
          φ =
        ∑ o, cR o * twistedDistribution μ₀ (R o).representation (hRadm o) (AR o) φ := by
    intro φ
    have h1 := congrArg (fun f : Distribution (GeneralLinear n F) => f φ) hcoef
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sub_apply]
      at h1
    have h2 : twistedDistribution μ₀ X.representation hXadm T φ =
        1 * twistedDistribution μ₀ D.representation hD AD φ +
          ∑ c : ι, coef c * twistedDistribution μ₀ (τ c).representation (hτadm c) (Aτ c) φ := by
      rw [h1]
      ring
    rw [Fintype.sum_option]
    exact h2
  -- Reindex by `Fin k`.
  let eι := Fintype.equivFin (Option ι)
  refine ⟨Fintype.card (Option ι), fun i => R (eι.symm i), fun i => inferInstance,
    fun i => inferInstance, fun i => (R (eι.symm i)).representation,
    fun i => hRadm (eι.symm i), fun i => AR (eι.symm i), fun i => cR (eι.symm i),
    fun i => hRirr (eι.symm i), fun i => hRA (eι.symm i), ?_, ⟨eι none, ?_⟩, ?_⟩
  · intro i j hij hne
    exact hij (eι.symm.injective (hRinj _ _ hne))
  · simp [cR]
  · intro μG _ φ
    have := LocalFieldTopology.generalLinear_secondCountableTopology F n
    obtain ⟨r, hr⟩ : ∃ r : NNReal, μG = r • μ₀ := ⟨_, Measure.isMulLeftInvariant_eq_smul μG μ₀⟩
    subst hr
    refine (twistedDistribution_smul_measure μ₀
      ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
      (isAdmissible_normalizedProductInduced B π hπ) r (inducedKappaIntertwiner B κ hκ π A hA)
      φ).trans ?_
    rw [hμ₀ φ, Finset.mul_sum, ← Equiv.sum_comp eι.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [twistedDistribution_smul_measure μ₀ (R (eι.symm i)).representation (hRadm (eι.symm i)) r
      (AR (eι.symm i)) φ]
    ring

end Reduction

end Langlands.BaseChange

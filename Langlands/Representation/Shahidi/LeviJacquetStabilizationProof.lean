import Langlands.Representation.Shahidi.LeviJacquetTruncation
import Langlands.Representation.Shahidi.LeviJacquetStatements
import Langlands.Representation.Shahidi.JacquetMultiplicityProof
import Langlands.Representation.NormalizedIntertwining.CocycleShahidiJacquet
import Langlands.Representation.Whittaker.TwoBlockJacquetCovarianceProof
import Langlands.Representation.Whittaker.LocalizationDual
import Langlands.Representation.Induction.RankCast
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Stabilization of the Jacquet integrals along Levi-stable truncations -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Whittaker
open scoped Pointwise

universe uF uV

private theorem eq_of_finite_covariance
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {U : Subgroup G} {θ : U →* ℂˣ} {ρ : Representation ℂ G V}
    (J : functionals U θ ρ) (f₀ : V) (h₀ : J.val f₀ = 1)
    (hline : ∀ J' : functionals U θ ρ, ∃ a : ℂ, J' = a • J) (f : V) :
    ∃ S : Finset U, ∀ I : V →ₗ[ℂ] ℂ, I f₀ = 1 →
      (∀ u ∈ S, ∀ v, I (ρ u v) = (θ u : ℂ) * I v) → I f = J.val f := by
  classical
  let w := f - J.val f • f₀
  have hw : J.val w = 0 := by
    simp [w, h₀, smul_eq_mul]
  have hmk : Jacquet.Localization.mk ρ U θ w = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    obtain ⟨a, ha⟩ := hline ((functionalsLocalizationDualEquiv U θ ρ).symm φ)
    have he := congrArg (fun J' : functionals U θ ρ => J'.val w) ha
    change ((functionalsLocalizationDualEquiv U θ ρ).symm φ).val w = a * J.val w at he
    simpa [hw] using he
  have hrel := (Jacquet.Localization.mk_eq_zero ρ U θ w).mp hmk
  obtain ⟨D, hD, hwD⟩ := Submodule.mem_span_finite_of_mem_span hrel
  choose uv huv using hD
  let S : Finset U := D.attach.image (fun d => (uv d.property).1)
  refine ⟨S, fun I hI hcov => ?_⟩
  have hker : Submodule.span ℂ (D : Set V) ≤ LinearMap.ker I := by
    apply Submodule.span_le.mpr
    intro d hd
    have hu : (uv hd).1 ∈ S :=
      Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩
    change I d = 0
    rw [← huv hd, map_sub, map_smul, hcov _ hu, smul_eq_mul, sub_self]
  have hIw : I w = 0 := hker hwD
  simpa [w, smul_eq_mul, hI, sub_eq_zero] using hIw

private theorem map_restrict_eq {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X)
    {μ : Measure X} {A : Set X} (hμ : μ.map e = μ) (hA : e ⁻¹' A = A) :
    (μ.restrict A).map e = μ.restrict A := by
  have h := e.restrict_map μ A
  rwa [hμ, hA, eq_comm] at h

section TwoBlock

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
private local instance : T2Space F.Carrier := (T₀).fieldT2
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable (m n : ℕ) {V₁ V₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier
local notation "Levi" => upperUnipotent (n + 1) F.Carrier × upperUnipotent (m + 1) F.Carrier
local notation "U" => upperUnipotent (m + 1 + (n + 1)) F.Carrier
local notation "Ind" => TwoBlockInducedCarrier F m n π₁ π₂
local notation "ρ" => twoBlockInduced F m n π₁ π₂
local notation "θ" => standardCharacter ψ (m + 1 + n)

private def cellIntegrand : Ind →ₗ[ℂ] (Mat → ℂ) :=
  (LinearMap.mulLeft ℂ (intertwiningJacquetKernel m n ψ)).comp
    (((pairFunctional ℓ₁ ℓ₂).compLeft Mat).comp (twoBlockRestriction F m n π₁ π₂))

local notation "j" => cellIntegrand F m n π₁ π₂ ψ ℓ₁ ℓ₂

private theorem continuous_cellIntegrand (f : Ind) : Continuous (j f) := by
  let := (T₀).generalLinearTopologicalGroup (m + 1 + (n + 1))
  have hpoint : Continuous (twoBlockCellPoint F m n) :=
    continuous_const.mul (continuous_intertwiningUnipotent (m + 1) (n + 1) F.Carrier)
  have hlc := (Induction.eval_isLocallyConstant (twoBlockParabolic F m n)
    (twoBlockInducingRepresentation F m n π₁ π₂) f).comp (pairFunctional ℓ₁ ℓ₂)
  exact (continuous_intertwiningJacquetKernel m n ψ).mul
    (hlc.comp_continuous hpoint).continuous

private theorem truncated_covariance (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁)
    (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂) (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (L : OpenAddSubgroup Mat) (u : U) (u₁ : upperUnipotent (m + 1) F.Carrier)
    (u₂ : upperUnipotent (n + 1) F.Carrier) (y : Mat)
    (hu : u.val = swapRank (m + 1) (n + 1) F.Carrier (blockSum (u₂.val, u₁.val)) *
      intertwiningUnipotent (m + 1) (n + 1) F.Carrier y)
    (hy : y ∈ L)
    (hL : (u₂, u₁) • (L : Set Mat) ⊆ L)
    (hLinv : ((u₂, u₁) : Levi)⁻¹ • (L : Set Mat) ⊆ L)
    (f : Ind) :
    (∫ x in (L : Set Mat), j (ρ u.val f) x ∂μ) =
      (θ u : ℂ) * ∫ x in (L : Set Mat), j f x ∂μ := by
  let ℓ := pairFunctional ℓ₁ ℓ₂
  let z := (standardCharacter ψ m u₁ : ℂ) * (standardCharacter ψ n u₂ : ℂ)
  let d := swapRank (m + 1) (n + 1) F.Carrier (blockSum (u₂.val, u₁.val))
  let fN := ρ (intertwiningUnipotent (m + 1) (n + 1) F.Carrier y) f
  let c := rectangularConj u₂.val u₁.val
  have hcov := twoBlockInducingWhittakerCovariance p F ψ m n π₁ π₂
    ℓ₁ hℓ₁ ℓ₂ hℓ₂ fN u₁ u₂
  have hμc : μ.map c = μ :=
    (jacquetDiagonalCovariance p F T₀ _ ψ m n ℓ μ u₁ u₂ z
      (twoBlockEval F m n π₁ π₂ fN) hcov).1
  have hpre_c : c ⁻¹' (L : Set Mat) = L := by
    ext x
    change ((u₂, u₁) : Levi)⁻¹ • x ∈ (L : Set Mat) ↔ x ∈ (L : Set Mat)
    constructor
    · intro hx
      have h := hL (Set.smul_mem_smul_set hx)
      rwa [smul_inv_smul] at h
    · intro hx
      exact hLinv (Set.smul_mem_smul_set hx)
  have hfull (x : Mat) :
      j (ρ u.val f) x = z * j fN (c x) := by
    have he : (fun g => twoBlockEval F m n π₁ π₂ fN (g * d)) =
        twoBlockEval F m n π₁ π₂ (ρ u.val f) := by
      funext g
      change twoBlockEval F m n π₁ π₂ f
        ((g * d) * intertwiningUnipotent (m + 1) (n + 1) F.Carrier y) =
          twoBlockEval F m n π₁ π₂ f (g * u.val)
      rw [mul_assoc, ← hu]
    change jacquetIntegrand m n ψ ℓ (twoBlockEval F m n π₁ π₂ (ρ u.val f)) x = _
    rw [← he]
    exact jacquetIntegrand_rightTranslate_unipotent_blockSum ψ ℓ u₁ u₂ z
      (twoBlockEval F m n π₁ π₂ fN) hcov x
  let : MeasurableAdd Mat :=
    inferInstanceAs (MeasurableAdd (Fin (n + 1) → Fin (m + 1) → F.Carrier))
  let t : Mat ≃ᵐ Mat := MeasurableEquiv.addRight y
  have hpre_t : t ⁻¹' (L : Set Mat) = L := by
    ext x
    change x + y ∈ L ↔ x ∈ L
    exact ⟨fun h => by simpa using L.sub_mem h hy, fun h => L.add_mem h hy⟩
  have htr (x : Mat) :
      j fN x = (intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ) * j f (t x) :=
    jacquetIntegrand_rightTranslate_intertwiningUnipotent ψ m n ℓ
      (twoBlockEval F m n π₁ π₂ f) y x
  have hchar : (θ u : ℂ) = z * (intertwiningCharacter m n ψ (Multiplicative.ofAdd y) : ℂ) := by
    let du : U := ⟨d, swapRank_mem_upperUnipotent _ _ _
      (blockSum_mem_upperUnipotent u₂ u₁)⟩
    let ny := intertwiningToUnipotent (m + 1) (n + 1) F.Carrier (Multiplicative.ofAdd y)
    have hu' : u = du * ny := Subtype.ext hu
    rw [hu', map_mul, Units.val_mul]
    rw [standardCharacter_exchanged_blockSum]
    rfl
  rw [hchar, mul_assoc]
  simp_rw [hfull]
  rw [integral_const_mul, ← integral_map_equiv c, map_restrict_eq c hμc hpre_c]
  simp_rw [htr]
  rw [integral_const_mul, ← integral_map_equiv t,
    map_restrict_eq t (map_add_right_eq_self μ y) hpre_t]

private theorem exists_apply_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) : ∃ v, ℓ v = 1 := by
  have h : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := h
  exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

private theorem exists_normalized_cell
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂) (hℓ₁ : ℓ₁ ≠ 0) (hℓ₂ : ℓ₂ ≠ 0)
    (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ f₀ : twoBlockCellSubmodule F m n π₁ π₂, (∫ x, j f₀.val x ∂μ) = 1 := by
  obtain ⟨Ψ, _, hΨ⟩ := NormalizedIntertwining.exists_normalizedShahidiCellCutoff m n ψ μ
  obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one ℓ₁ hℓ₁
  obtain ⟨v₂, hv₂⟩ := exists_apply_eq_one ℓ₂ hℓ₂
  obtain ⟨f₀, hf₀, hres⟩ := twoBlockCellSection p F m n π₁ π₂ h₁ h₂ Ψ (pairTensor v₁ v₂)
  refine ⟨⟨f₀, hf₀⟩, ?_⟩
  rw [← hΨ]
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change _ * pairFunctional ℓ₁ ℓ₂ (twoBlockRestriction F m n π₁ π₂ f₀ x) = _
  rw [hres, map_smul, pairFunctional_pairTensor, hv₁, hv₂, mul_one, smul_eq_mul, mul_one]

/-- In the multiplicity-one case, any Whittaker extension of the two-block cell
integral is nonzero and agrees with every stabilized Levi truncation. -/
theorem twoBlockJacquetStabilizes_of_agreesWithCell
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂)
    (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂)
    (hℓ₁₀ : ℓ₁ ≠ 0) (hℓ₂₀ : ℓ₂ ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure]
    (J : glFunctionals ψ (m + 1 + n) ρ)
    (hJ : ∀ f : twoBlockCellSubmodule F m n π₁ π₂,
      J.val f.val = ∫ x, jacquetIntegrand m n ψ (pairFunctional ℓ₁ ℓ₂)
        (twoBlockEval F m n π₁ π₂ f.val) x ∂μ)
    (hline : J.val ≠ 0 → ∀ J' : glFunctionals ψ (m + 1 + n) ρ, ∃ a : ℂ, J' = a • J) :
    J.val ≠ 0 ∧ ∀ f : Ind, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂) μ
      (twoBlockEval F m n π₁ π₂ f) (J.val f) := by
  classical
  obtain ⟨f₀, hnorm⟩ := exists_normalized_cell F m n π₁ π₂ ψ ℓ₁ ℓ₂ h₁ h₂ hℓ₁₀ hℓ₂₀ μ
  have h₀ : J.val f₀.val = 1 := (hJ f₀).trans hnorm
  have hJ₀ : J.val ≠ 0 := by
    intro h
    simp [h] at h₀
  refine ⟨hJ₀, fun f => ?_⟩
  obtain ⟨S, hS⟩ := eq_of_finite_covariance J f₀.val h₀ (hline hJ₀) f
  choose u₁ u₂ y hu using fun u : S =>
    upperUnipotent_exchanged_factorization (Nat.succ_pos m) (Nat.succ_pos n) u.val
  let d (u : S) : Levi := (u₂ u, u₁ u)
  obtain ⟨Γ, hΓ, hΓd⟩ := exists_compactOpen_levi_contains F
    (Set.range d) (Set.finite_range d).isCompact
  have hf₀ : HasCompactSupport (j f₀.val) :=
    (f₀.property.2.comp_left (map_zero (pairFunctional ℓ₁ ℓ₂))).mul_left
  obtain ⟨K, hK, hKcontains, _⟩ := exists_compactOpen_radical_contains F Γ hΓ
    (tsupport (j f₀.val) ∪ Set.range y) (hf₀.union (Set.finite_range y).isCompact)
  refine ⟨Γ, hΓ, K, hK, fun L hL hKL hstable => ?_⟩
  have hi (v : Ind) : IntegrableOn (j v) (L : Set Mat) μ :=
    (continuous_cellIntegrand F m n π₁ π₂ ψ ℓ₁ ℓ₂ v).continuousOn.integrableOn_compact hL
  let I : Ind →ₗ[ℂ] ℂ :=
    { toFun v := ∫ x in (L : Set Mat), j v x ∂μ
      map_add' v w := by
        simp only [map_add, Pi.add_apply]
        exact integral_add (hi v) (hi w)
      map_smul' a v := by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply]
        exact integral_smul a (j v) }
  have hI : I f₀.val = 1 := by
    change (∫ x in (L : Set Mat), j f₀.val x ∂μ) = 1
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero
      (Filter.Eventually.of_forall fun x hx => ?_)).trans hnorm
    exact image_eq_zero_of_notMem_tsupport fun hx' => hx (hKL (hKcontains (Or.inl hx')))
  refine ⟨hi f, hS I hI fun u hSu v => ?_⟩
  let u' : S := ⟨u, hSu⟩
  have hd : d u' ∈ Γ := hΓd (Set.mem_range_self u')
  exact truncated_covariance F m n π₁ π₂ ψ ℓ₁ ℓ₂ hℓ₁ hℓ₂ μ L u (u₁ u') (u₂ u') (y u')
    (hu u') (hKL (hKcontains (Or.inr (Set.mem_range_self u'))))
    (hstable _ hd) (hstable _ (Γ.inv_mem hd)) v

set_option maxHeartbeats 1500000 in
private theorem sourceJacquetStabilization
    (hψ : (T₀).additiveConductor ψ = 0) (h₁ : IsGeneric ψ m π₁) (h₂ : IsGeneric ψ n π₂)
    (hℓ₁ : ℓ₁ ∈ glFunctionals ψ m π₁) (hℓ₂ : ℓ₂ ∈ glFunctionals ψ n π₂)
    (hℓ₁₀ : ℓ₁ ≠ 0) (hℓ₂₀ : ℓ₂ ≠ 0) (s : ℂ) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ J : glFunctionals ψ (m + 1 + n)
        ((T₀).shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂),
      J.val ≠ 0 ∧ (T₀).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ J.val := by
  let σ₁ := twist ((T₀).determinantComplexPower (m + 1) (s / 2)) π₁
  let σ₂ := twist ((T₀).determinantComplexPower (n + 1) (-(s / 2))) π₂
  let L₁ := twistFunctional _ _ _
    (determinantComplexPower_upperUnipotent F (m + 1) (s / 2)) π₁ ⟨ℓ₁, hℓ₁⟩
  let L₂ := twistFunctional _ _ _
    (determinantComplexPower_upperUnipotent F (n + 1) (-(s / 2))) π₂ ⟨ℓ₂, hℓ₂⟩
  have hσ₁ : IsSmooth σ₁ := (isSmooth_twist_iff _ π₁
    ((T₀).isOpen_ker_determinantComplexPower (m + 1) (s / 2))).mpr h₁.2.1.1
  have hσ₂ : IsSmooth σ₂ := (isSmooth_twist_iff _ π₂
    ((T₀).isOpen_ker_determinantComplexPower (n + 1) (-(s / 2)))).mpr h₂.2.1.1
  obtain ⟨J, hJ⟩ := twoBlockJacquetFunctionalExtension p F m n σ₁ σ₂ ψ
    ℓ₁ L₁.property ℓ₂ L₂.property μ
  refine ⟨J, twoBlockJacquetStabilizes_of_agreesWithCell F m n σ₁ σ₂ ψ ℓ₁ ℓ₂
    hσ₁ hσ₂ L₁.property L₂.property hℓ₁₀ hℓ₂₀ μ J hJ ?_⟩
  intro hJ₀ J'
  obtain ⟨a, ha⟩ := ((T₀).shahidiInducedWhittakerMultiplicityOne m n ψ hψ
    V₁ V₂ π₁ π₂ h₁ h₂ s).1 J.val J.property hJ₀ J'.val J'.property
  exact ⟨a, Subtype.ext ha⟩

end TwoBlock

private theorem swapRank_blockWeyl_rev {R : Type uF} [CommRing R] (a b : ℕ) :
    swapRank a b R (blockWeyl b a R) = (blockWeyl a b R)⁻¹ := by
  have h (j : Fin (a + b)) :
      Fin.cast (Nat.add_comm b a) (blockWeylPermutation b a (Fin.cast (Nat.add_comm a b) j)) =
        (blockWeylPermutation a b).symm j := by
    induction j using Fin.addCases with
    | left j => rw [blockWeylPermutation_first, blockWeylPermutation_symm_first]
    | right j => rw [blockWeylPermutation_second, blockWeylPermutation_symm_second]
  apply Units.ext
  ext i j
  change blockWeyl b a R (Fin.cast (Nat.add_comm a b) i) (Fin.cast (Nat.add_comm a b) j) =
    ((blockWeyl a b R)⁻¹) i j
  rw [blockWeyl_entry, blockWeyl, permutation_inv, permutation_entry]
  have he : blockWeylPermutation b a (Fin.cast (Nat.add_comm a b) j) =
      Fin.cast (Nat.add_comm a b) i ↔ (blockWeylPermutation a b).symm j = i := by
    rw [← h]
    constructor
    · intro he
      simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
        congrArg (Fin.cast (Nat.add_comm b a)) he
    · intro he
      simpa only [Fin.cast_cast, Fin.cast_refl, id_eq] using
        congrArg (Fin.cast (Nat.add_comm a b)) he
  exact if_congr he rfl rfl

private theorem standardCharacter_rankCast {R : Type uF} [CommRing R] [TopologicalSpace R]
    (ψ : UnitaryAdditiveCharacter R) {a b : ℕ} (h : a = b)
    (u : upperUnipotent (a + 1) R) (v : upperUnipotent (b + 1) R)
    (hcast : reindex (finCongr (congrArg (· + 1) h)) u.val = v.val) :
    standardCharacter ψ a u = standardCharacter ψ b v := by
  subst b
  have hu : reindex (finCongr (rfl : a + 1 = a + 1)) u.val = u.val := by
    apply Units.ext
    ext i j
    rfl
  have huv : u = v := Subtype.ext (hu.symm.trans hcast)
  subst v
  rfl

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg Shahidi Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Target

variable {m n : ℕ} (s : ℂ) {V₁ V₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "eG" => swapRank (m + 1) (n + 1) F.Carrier

/-- Arithmetic reindexing identifies Shahidi's target with the source for the reversed
pair and negated parameter. The map precomposes a section with `swapRank`. -/
def shahidiTargetReversedSourceEquiv :
    Representation.Equiv ((T.shahidiTarget ha hb s π₁ π₂).comp (eG).toMonoidHom)
      (T.shahidiSource hb ha (-s) π₂ π₁) :=
  T.normalizedProductInducedRankCastEquiv (twoBlocks (n + 1) (m + 1) hb ha)
    (Nat.add_comm (n + 1) (m + 1)) (V := pairCarrier V₂ V₁) (T.shahidiTwistedPair (-s) π₂ π₁)

@[simp]
theorem shahidiTargetReversedSourceEquiv_eval
    (f : T.ShahidiTargetSpace ha hb s π₁ π₂) (g : GeneralLinear (n + 1 + (m + 1)) F.Carrier) :
    T.shahidiSourceEval hb ha (-s) π₂ π₁ (T.shahidiTargetReversedSourceEquiv s π₁ π₂ f) g =
      T.shahidiTargetEval ha hb s π₁ π₂ f (eG g) := rfl

variable [MeasurableSpace F.Carrier]
variable (ψ : letI := T.topology; UnitaryAdditiveCharacter F.Carrier)
  (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)

/-- The two integrands coincide pointwise under arithmetic reindexing with the reversed
pair. Both truncations therefore use the same subgroups and Haar measure. -/
theorem isLeviTargetJacquetFunctional_of_reversedSource
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    (Λ : T.ShahidiSourceSpace hb ha (-s) π₂ π₁ →ₗ[ℂ] ℂ)
    (hΛ : T.IsLeviSourceJacquetFunctional (-s) π₂ π₁ ψ ℓ₂ ℓ₁ μ Λ) :
    T.IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂ μ
      (Λ.comp (T.shahidiTargetReversedSourceEquiv s π₁ π₂).toLinearMap) := by
  let := T.topology
  let := localCoefficientGammaTopologicalRing T
  intro f
  apply HasActionStableIntegral.congr (hΛ (T.shahidiTargetReversedSourceEquiv s π₁ π₂ f))
  intro x
  simp only [jacquetIntegrand_apply, swappedJacquetIntegrand_apply,
    intertwiningJacquetKernel_eq_neg_corner, upperJacquetKernel_eq_neg_corner,
    shahidiTargetReversedSourceEquiv_eval, map_mul, swapRank_blockWeyl_rev]
  have hx : eG (intertwiningUnipotent (n + 1) (m + 1) F.Carrier x) =
      upper (m + 1) (n + 1) F.Carrier x :=
    (eG).apply_symm_apply _
  rw [hx]

end Target

set_option maxHeartbeats 1500000 in
/-- The source and target Jacquet integrals of Shahidi stabilize along compact open
truncations normalized by sufficiently large compact open Levi unipotent subgroups. -/
theorem leviShahidiJacquetStabilization (m n : ℕ) :
    T.LeviShahidiJacquetStabilizationStatement.{uF, uV} m n := by
  rw [eq_canonicalTopologicalData T]
  intro ψ hψ ν ν' V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂ ℓ₁ hℓ₁ ℓ₂ hℓ₂ hℓ₁₀ hℓ₂₀ s
  let T₀ := F.canonicalTopologicalData
  let := T₀.topology
  let := T₀.valuativeRel
  let := T₀.localField
  let := T₀.secondCountableTopology
  let := T₀.fieldT2
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  constructor
  · obtain ⟨J, hJ₀, hJ⟩ := sourceJacquetStabilization F m n π₁ π₂ ψ ℓ₁ ℓ₂
      hψ h₁ h₂ hℓ₁ hℓ₂ hℓ₁₀ hℓ₂₀ s (rectangularMeasure ν (n + 1) (m + 1))
    exact ⟨J.val, hJ, J.property, hJ₀⟩
  · obtain ⟨J, hJ₀, hJ⟩ := sourceJacquetStabilization F n m π₂ π₁ ψ ℓ₂ ℓ₁
      hψ h₂ h₁ hℓ₂ hℓ₁ hℓ₂₀ hℓ₁₀ (-s) (rectangularMeasure ν' (m + 1) (n + 1))
    let e := T₀.shahidiTargetReversedSourceEquiv s π₁ π₂
    let Λ := J.val.comp e.toLinearMap
    refine ⟨Λ, T₀.isLeviTargetJacquetFunctional_of_reversedSource s π₁ π₂ ψ ℓ₁ ℓ₂ _ _ hJ,
      ?_, ?_⟩
    · intro u f
      let r := swapRank (m + 1) (n + 1) F.Carrier
      let v : upperUnipotent (n + 1 + (m + 1)) F.Carrier :=
        ⟨r.symm u.val, swapRank_mem_upperUnipotent (n + 1) (m + 1) F.Carrier u.property⟩
      have hv : r v.val = u.val := r.apply_symm_apply _
      have hranks : n + 1 + m = m + 1 + n := Nat.add_right_comm n 1 m |>.trans
        ((congrArg (· + 1) (Nat.add_comm n m)).trans (Nat.add_right_comm m n 1))
      have hc : standardCharacter ψ (n + 1 + m) v = standardCharacter ψ (m + 1 + n) u :=
        standardCharacter_rankCast ψ hranks v u hv
      have he : e (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂ (r v.val) f) =
          T₀.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-s) π₂ π₁ v.val (e f) :=
        Representation.IntertwiningMap.isIntertwining
          (ρ := (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂).comp r.toMonoidHom)
          (σ := T₀.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-s) π₂ π₁)
          e.toIntertwiningMap v.val f
      rw [hv] at he
      change J.val (e (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂ u.val f)) =
        (standardCharacter ψ (m + 1 + n) u : ℂ) * J.val (e f)
      rw [he, ← hc]
      exact J.property v (e f)
    · intro h
      apply hJ₀
      ext f
      obtain ⟨g, rfl⟩ := e.toLinearEquiv.surjective f
      exact congrArg (fun L => L g) h

end Langlands.PadicField.TopologicalData

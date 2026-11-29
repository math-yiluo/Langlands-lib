import Langlands.Analysis.Local.LieChartWeyl
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta

/-! # Weyl's integration formula for a subgroup and subalgebra equal to the torus and centralizer -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.Analysis.WeylChart

open Metric Set _root_.Topology MeasureTheory Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal

universe u v

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [ProperSpace F]
  {R : Type v} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R] [CompleteSpace R]
  [IsUltrametricDist R] [MeasurableSpace R] [BorelSpace R]
  [MeasurableSpace Rˣ] [BorelSpace Rˣ]

/-- The conjugation orbit map `(H g, y) ↦ g⁻¹ y g` for a subgroup `H` of units contained in a
commutative subalgebra `C`. -/
def conjOrbitMap {H : Subgroup Rˣ} {C : Subalgebra F R} (hHC : ∀ h : H, ((h : Rˣ) : R) ∈ C)
    (hcomm : ∀ a b : C, a * b = b * a) : LeftQuotient H × C → R :=
  fun p => descend H (fun g : Rˣ => ((g⁻¹ : Rˣ) : R) * (p.2 : R) * (g : R))
    (fun k g => by
      have hk : ((k.val : Rˣ) : R) * (p.2 : R) = (p.2 : R) * ((k.val : Rˣ) : R) :=
        congrArg Subtype.val (hcomm ⟨_, hHC k⟩ p.2)
      have hy : (((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) * ((k.val : Rˣ) : R) = p.2 := by
        rw [mul_assoc, ← hk, ← mul_assoc, Units.inv_mul, one_mul]
      simp only [mul_inv_rev, Units.val_mul]
      rw [show ((g⁻¹ : Rˣ) : R) * (((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) *
          (((k.val : Rˣ) : R) * (g : R)) = ((g⁻¹ : Rˣ) : R) *
          ((((k.val)⁻¹ : Rˣ) : R) * (p.2 : R) * ((k.val : Rˣ) : R)) * (g : R) by
        simp only [mul_assoc], hy]) p.1

@[simp] theorem conjOrbitMap_mk {H : Subgroup Rˣ} {C : Subalgebra F R}
    (hHC : ∀ h : H, ((h : Rˣ) : R) ∈ C) (hcomm : ∀ a b : C, a * b = b * a) (g : Rˣ) (y : C) :
    conjOrbitMap hHC hcomm (leftQuotientMap H g, y) = ((g⁻¹ : Rˣ) : R) * (y : R) * (g : R) :=
  rfl

theorem continuous_conjOrbitMap {H : Subgroup Rˣ} {C : Subalgebra F R}
    (hHC : ∀ h : H, ((h : Rˣ) : R) ∈ C) (hcomm : ∀ a b : C, a * b = b * a) :
    Continuous (conjOrbitMap hHC hcomm) := by
  have hq := (leftQuotient_isOpenQuotientMap H).prodMap (IsOpenQuotientMap.id (X := C))
  apply hq.continuous_comp_iff.mp
  change Continuous (fun p : Rˣ × C => ((p.1⁻¹ : Rˣ) : R) * (p.2 : R) * (p.1 : R))
  exact ((Units.continuous_val.comp continuous_fst.inv).mul
    (continuous_subtype_val.comp continuous_snd)).mul (Units.continuous_val.comp continuous_fst)

/-- **Weyl's integration formula for one centralizer**, for a subgroup `H` equal to the torus of
`γ` and a subalgebra `C` equal to its centralizer subalgebra. -/
theorem lintegral_conjOrbitMap_of_eq {γ : Rˣ} (hγ : IsRegularPosition F γ) {H : Subgroup Rˣ}
    (hH : H = torusGroup γ) {C : Subalgebra F R} (hC : C = centralizerAlg F γ)
    (hHC : ∀ h : H, ((h : Rˣ) : R) ∈ C) (hcomm : ∀ a b : C, a * b = b * a)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (μ : Measure Rˣ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (μT : Measure H) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μ μT ν)
    (μC : Measure C) [μC.IsAddHaarMeasure] (μR : Measure R)
    [μR.IsAddHaarMeasure] (hconj : ∀ g : Rˣ, μR.map (unitConj g) = μR)
    (hfin : ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).FiniteIndex) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ f : R → ℝ≥0∞, Measurable f →
      ∫⁻ p, transverseWeight F γ ⟨(p.2 : R), hC.le p.2.property⟩ *
          f (conjOrbitMap hHC hcomm p) ∂(ν.prod μC) =
        (((torusGroup γ).subgroupOf (cartanNormalizer F γ)).index : ℝ≥0∞) * K *
          ∫⁻ x in conjOrbitMap hHC hcomm ''
            {p | IsTransverselyRegular (F := F) (hC.le p.2.property)}, f x ∂μR := by
  subst hH
  subst hC
  exact lintegral_lieOrbitMap hγ hcomm μ μT ν hν μC μR hconj hfin

section WeylIndex

/-- Conjugation `x ↦ g⁻¹ x g` by a unit, as an algebra endomorphism. -/
def unitConjAlgHom (g : Rˣ) : R →ₐ[F] R where
  toFun := unitConj g
  map_one' := by simp
  map_mul' a b := unitConj_map_mul g a b
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' c := by
    rw [unitConj_apply, mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul]

@[simp] theorem unitConjAlgHom_apply (g : Rˣ) (x : R) : unitConjAlgHom (F := F) g x = unitConj g x :=
  rfl

/-- If the centralizer subalgebra of `γ` is commutative and reduced, the torus has finite index in
the normalizer of the centralizer: `n T ↦ n γ n⁻¹` embeds the cosets into the roots of the
minimal polynomial of `γ` in the centralizer, which are finitely many. -/
theorem finiteIndex_torusGroup_cartanNormalizer {γ : Rˣ}
    (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a) [IsReduced (centralizerAlg F γ)] :
    ((torusGroup γ).subgroupOf (cartanNormalizer F γ)).FiniteIndex := by
  let : CommRing (centralizerAlg F γ) := { (inferInstance : Ring (centralizerAlg F γ)) with
    mul_comm := hcomm }
  have : FiniteDimensional F (centralizerAlg F γ) :=
    inferInstanceAs (FiniteDimensional F (centralizerAlg F γ).toSubmodule)
  set N := cartanNormalizer F γ
  set H := (torusGroup γ).subgroupOf N
  have hγC : (γ : R) ∈ centralizerAlg F γ :=
    (Subalgebra.mem_centralizer_iff F).2 fun z hz => by rw [Set.mem_singleton_iff.1 hz]
  have hmem (n : N) : unitConj (n : Rˣ)⁻¹ (γ : R) ∈ centralizerAlg F γ :=
    ((mem_cartanNormalizer.1 n.property) _ hγC).2
  let φ : N → centralizerAlg F γ := fun n => ⟨unitConj (n : Rˣ)⁻¹ (γ : R), hmem n⟩
  have hφ (a b : N) : φ a = φ b ↔ a⁻¹ * b ∈ H := by
    rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, mem_torusGroup_iff]
    constructor
    · intro h
      have h' : unitConj (a : Rˣ)⁻¹ (γ : R) = unitConj (b : Rˣ)⁻¹ (γ : R) := congrArg Subtype.val h
      have h2 : (γ : R) = unitConj ((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ (γ : R) := by
        have h3 := congrArg (unitConj (a : Rˣ)) h'
        rwa [unitConj_apply_unitConj_inv, ← unitConj_mul_apply,
          show (b : Rˣ)⁻¹ * (a : Rˣ) = ((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ by group] at h3
      rw [unitConj_apply, inv_inv] at h2
      calc (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) * (γ : R)
          = (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) * (γ : R) *
              ((((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ : Rˣ) : R) * (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) := by
            simp only [mul_assoc, Units.inv_mul, mul_one]
        _ = (γ : R) * (((a : Rˣ)⁻¹ * (b : Rˣ) : Rˣ) : R) := by rw [← h2]
    · intro h
      apply Subtype.ext
      change unitConj (a : Rˣ)⁻¹ (γ : R) = unitConj (b : Rˣ)⁻¹ (γ : R)
      have hb : ((b : Rˣ))⁻¹ = ((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ * (a : Rˣ)⁻¹ := by group
      have h' : ((((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ : Rˣ) : R) * (γ : R) =
          (γ : R) * ((((a : Rˣ)⁻¹ * (b : Rˣ))⁻¹ : Rˣ) : R) := by
        rw [← mem_torusGroup_iff] at h ⊢
        exact inv_mem h
      rw [hb, unitConj_mul_apply, unitConj_eq_self_of_commute h']
  have hp0 : minpoly F (γ : R) ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F _)
  have hS := Langlands.HarmonicAnalysis.UnitConjugation.finite_setOf_aeval_eq_zero F (C := centralizerAlg F γ) hp0
  let ψ : N ⧸ H → centralizerAlg F γ :=
    Quotient.lift φ fun a b hab => (hφ a b).2 (QuotientGroup.leftRel_apply.1 hab)
  have hψinj : Function.Injective ψ := by
    intro qa qb h
    induction qa using Quotient.inductionOn with
    | h a =>
    induction qb using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    change QuotientGroup.leftRel _ a b
    rw [QuotientGroup.leftRel_apply]
    exact (hφ a b).1 h
  have hψS (q : N ⧸ H) : ψ q ∈ {c : centralizerAlg F γ | Polynomial.aeval c (minpoly F (γ : R)) = 0} := by
    induction q using Quotient.inductionOn with
    | h n =>
    apply Subtype.ext
    rw [Polynomial.aeval_subalgebra_coe, ZeroMemClass.coe_zero]
    change Polynomial.aeval (unitConjAlgHom (F := F) (n : Rˣ)⁻¹ (γ : R)) (minpoly F (γ : R)) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have := hS.to_subtype
  have : Finite (N ⧸ H) :=
    Finite.of_injective (fun q => (⟨ψ q, hψS q⟩ : {c : centralizerAlg F γ //
        c ∈ {c : centralizerAlg F γ | Polynomial.aeval c (minpoly F (γ : R)) = 0}}))
      fun a b h => hψinj (congrArg Subtype.val h)
  exact Subgroup.finiteIndex_of_finite_quotient

end WeylIndex

section Eta

open Langlands.HarmonicAnalysis.UnitConjugation

variable {γ : Rˣ}

/-- Transversal regularity is the nonvanishing of the determinant of the transverse commutator. -/
theorem isTransverselyRegular_iff_det_ne_zero {y : R} (hy : y ∈ centralizerAlg F γ) :
    IsTransverselyRegular (F := F) hy ↔ LinearMap.det (transverseAd (F := F) hy) ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff]
  rfl

/-- If the transverse space carries a modulus `m` with `addHaar.map L = (m (det L))⁻¹ • addHaar`
for every linear automorphism `L`, and `m 0 = 0`, then the Weyl weight is `m` of the determinant
of the transverse commutator. -/
theorem transverseWeight_eq_of_scaling (m : F → ℝ≥0∞) (hm0 : m 0 = 0)
    (hm : ∀ L : LinearMap.range (defect F γ) ≃ₗ[F] LinearMap.range (defect F γ),
      (addHaar : Measure (LinearMap.range (defect F γ))).map L =
        (m (LinearMap.det (L : LinearMap.range (defect F γ) →ₗ[F] LinearMap.range (defect F γ))))⁻¹ •
          addHaar)
    (y : centralizerAlg F γ) :
    transverseWeight F γ y = m (LinearMap.det (transverseAd (F := F) y.property)) := by
  by_cases hreg : IsTransverselyRegular (F := F) y.property
  · have hmem : y ∈ transverseRegularSet F γ := hreg
    rw [transverseWeight, Set.indicator_of_mem hmem]
    obtain ⟨h0, htop, hmap⟩ := map_transverseAd_eq_smul hreg
    have h := hm (LinearEquiv.ofBijective _ hreg)
    change (addHaar : Measure (LinearMap.range (defect F γ))).map
      (transverseAd (F := F) y.property) = _ at h
    rw [hmap] at h
    have hB0 : (addHaar : Measure (LinearMap.range (defect F γ))) (closedBall 0 1) ≠ 0 :=
      (measure_closedBall_pos _ _ one_pos).ne'
    have hBtop : (addHaar : Measure (LinearMap.range (defect F γ))) (closedBall 0 1) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_ne_top
    have h1 := congrArg (fun μ : Measure (LinearMap.range (defect F γ)) => μ (closedBall 0 1)) h
    simp only [Measure.smul_apply, smul_eq_mul] at h1
    rw [ENNReal.mul_left_inj hB0 hBtop] at h1
    rw [h1, inv_inv]
    rfl
  · have hnot : y ∉ transverseRegularSet F γ := hreg
    rw [transverseWeight, Set.indicator_of_notMem hnot]
    rw [isTransverselyRegular_iff_det_ne_zero, not_not] at hreg
    rw [hreg, hm0]

variable (hγ : IsRegularPosition F γ) (hcomm : ∀ a b : centralizerAlg F γ, a * b = b * a)
include hγ hcomm

/-- When the centralizer has the dimension of the rank, the determinant of the transverse
commutator at `y` is Harish-Chandra's `η(y)`. -/
theorem det_transverseAd_eq_adjointEta (hdim : Module.finrank F (centralizerAlg F γ) =
    lieAlgebraRank F R) {y : R} (hy : y ∈ centralizerAlg F γ) :
    LinearMap.det (transverseAd (F := F) hy) = adjointEta F y := by
  have hV : ∀ v ∈ LinearMap.range (defect F γ), adjointEndomorphism F y v ∈
      LinearMap.range (defect F γ) := by
    intro v hv
    have h := commutator_mem_range_defect hy hv
    rw [adjointEndomorphism_apply, show y * v - v * y = -(v * y - y * v) by abel]
    exact neg_mem h
  have hT : transverseAd (F := F) hy = -((adjointEndomorphism F y).restrict hV) := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    simp only [transverseAd_apply, LinearMap.neg_apply, Submodule.coe_neg,
      LinearMap.coe_restrict_apply, adjointEndomorphism_apply]
    abel
  rw [hT, adjointEta_eq_det_neg_restrict F hcomm hγ.symm hdim hy hV]

end Eta

end Langlands.Analysis.WeylChart

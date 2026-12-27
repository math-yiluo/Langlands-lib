import Langlands.Stabilization.Ordinary.Spectral.ValuationLattice
import Langlands.Stabilization.Ordinary.Spectral.LocalSchwartz
import Mathlib.RingTheory.Localization.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Real linear forms on the realized logarithmic heights -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

open Module CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Plancherel Langlands.Endoscopy
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Schwartz
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

section Forms

variable {J κ : Type*}

/-- An integrally independent family with all entries in one discrete
cyclic group remains independent over the reals. -/
theorem real_independent_of_cyclic [Fintype J] {v : J → κ → ℝ} (hv : LinearIndependent ℤ v)
    {c : ℝ} (hc : c ≠ 0) (h : ∀ i k, ∃ n : ℤ, v i k = n • c) :
    LinearIndependent ℝ v := by
  have hq := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hv
  refine Fintype.linearIndependent_iff.mpr fun a ha j => ?_
  by_contra hj
  obtain ⟨d, hd⟩ := Projective.exists_dual_ne_zero ℚ (mul_ne_zero hj hc)
  apply hd
  refine Fintype.linearIndependent_iff.mp hq (fun i => d (a i * c)) ?_ j
  funext k
  have hk : ∑ i, a i • v i k = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using congrFun ha k
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
  calc
    _ = ∑ i, (d (a i • v i k) : ℝ) * c := by
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨n, hn⟩ := h i k
      rw [hn, smul_comm (a i) n, map_zsmul, smul_eq_mul, Rat.smul_def, zsmul_eq_mul,
        zsmul_eq_mul]
      push_cast
      ring
    _ = 0 := by rw [← Finset.sum_mul, ← Rat.cast_sum, ← map_sum, hk, map_zero]; simp

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {L : AddSubgroup V}

theorem extend_height_form (b : Basis J ℤ L)
    (hb : LinearIndependent ℝ (fun i => (b i : V))) (l : L →+ ℝ) :
    ∃ t : V →ₗ[ℝ] ℝ, ∀ x : L, t x = l x := by
  let f := (Basis.span hb).constr ℝ (fun i => l (b i))
  obtain ⟨t, ht⟩ := f.exists_extend
  have he : (t.toAddMonoidHom.comp L.subtype).toIntLinearMap = l.toIntLinearMap := by
    apply b.ext
    intro i
    have h := LinearMap.congr_fun ht (Basis.span hb i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Basis.coe_span_apply] at h
    exact h.trans ((Basis.span hb).constr_basis ℝ (fun j => l (b j)) i)
  exact ⟨t, fun x => LinearMap.congr_fun he x⟩

theorem rapidlyDecreasing_reindex {W : Type*} [AddCommGroup W] [Module ℝ W]
    {D : AddSubgroup W} (b : Basis J ℤ L)
    (hb : LinearIndependent ℝ (fun i => (b i : V))) (e : L ≃+ D)
    {a : L → ℂ} (ha : RapidlyDecreasing a) :
    RapidlyDecreasing (Λ := D) (fun x => a (e.symm x)) := by
  intro l k
  obtain ⟨t, ht⟩ := extend_height_form b hb
    (l.toAddMonoidHom.comp (D.subtype.comp e.toAddMonoidHom))
  obtain ⟨C, hC⟩ := ha t k
  refine ⟨C, fun x => ?_⟩
  have h := hC (e.symm x)
  rw [ht] at h
  change |l (e (e.symm x)).val| ^ k * ‖a (e.symm x)‖ ≤ C at h
  rw [e.apply_symm_apply] at h
  exact h

end Forms

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : GroupScheme (Spec (CommRingCat.of F))} {θ : M ≅ M}

theorem heightImage_real_independent {J : Type*} [Fintype J] (b : Basis J ℤ (HeightImage θ)) :
    LinearIndependent ℝ (fun i => (b i : FixedCharacter θ → ℝ)) := by
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  refine real_independent_of_cyclic
    (b.linearIndependent.map' (HeightImage θ).toIntSubmodule.subtype
      (Submodule.ker_subtype _)) (neg_ne_zero.mpr (Real.log_pos hq).ne') ?_
  intro i χ
  obtain ⟨g, hg⟩ := (b i).property
  refine ⟨(rationalCharacterValuation M g.toMul).toAdd χ.val, ?_⟩
  rw [← hg]
  change (localHeight M g.toMul).toAdd χ.val = _
  rw [localHeight_apply, rationalNormLogarithm_eq_intValuation, zsmul_eq_mul, mul_comm]

/-- The integral basis of the actual logarithmic image induced by valuation coordinates. -/
def ordinaryHeightBasis (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M) :
    Basis (Fin (rationalImageRank M)) ℤ (HeightImage θ) :=
  ((Pi.basisFun ℝ (Fin (rationalImageRank M))).restrictScalars ℤ).map
    (ordinaryLogEquiv hM hθ).symm.toIntLinearEquiv

theorem ordinaryLogEquiv_rapid (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    (a : HeightImage θ → ℂ) :
    RapidlyDecreasing a ↔ Rapid (L := (valuationLattice M).toIntSubmodule)
      (fun x => a ((ordinaryLogEquiv hM hθ).symm x)) := by
  let e := ordinaryLogEquiv hM hθ
  let b : Basis _ ℤ (valuationLattice M) :=
    (Pi.basisFun ℝ (Fin (rationalImageRank M))).restrictScalars ℤ
  refine Iff.trans ?_ (rapid_iff_linear (Λ := valuationLattice M) (fun x => a (e.symm x))).symm
  constructor
  · intro h
    exact rapidlyDecreasing_reindex (ordinaryHeightBasis hM hθ)
      (heightImage_real_independent _) e h
  · intro h
    have hb : LinearIndependent ℝ (fun i => (b i : Fin (rationalImageRank M) → ℝ)) := by
      let v := Pi.basisFun ℝ (Fin (rationalImageRank M))
      have he : (fun i => (b i : Fin (rationalImageRank M) → ℝ)) = ⇑v :=
        funext fun i => v.restrictScalars_apply ℤ i
      rw [he]
      exact v.linearIndependent
    have hr := rapidlyDecreasing_reindex b hb e.symm h
    simpa only [e, AddEquiv.symm_symm, AddEquiv.symm_apply_apply] using hr

theorem ordinaryLogEquiv_moments (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    {a : HeightImage θ → ℂ} (ha : RapidlyDecreasing a) (k : ℕ) :
    Summable (fun x => ‖a x‖ * (1 + ‖ordinaryLogEquiv hM hθ x‖) ^ k) := by
  let _ : DiscreteTopology (valuationLattice M).toIntSubmodule :=
    ZSpan.discreteTopology_pi_basisFun
  have hm := ((ordinaryLogEquiv_rapid hM hθ a).mp ha).moments k
  apply (ordinaryLogEquiv hM hθ).symm.summable_iff.mp
  let e := ordinaryLogEquiv hM hθ
  change Summable (fun x => ‖a (e.symm x)‖ * (1 + ‖e (e.symm x)‖) ^ k)
  simp only [e.apply_symm_apply]
  exact hm

theorem summable_of_height_decay (hM : IsConnectedReductive M) (hθ : θ = Iso.refl M)
    {a : HeightImage θ → ℂ} (ha : RapidlyDecreasing a) : Summable a := by
  apply Summable.of_norm
  simpa only [pow_zero, mul_one] using ordinaryLogEquiv_moments hM hθ ha 0

end Langlands.Stabilization.Ordinary.Spectral

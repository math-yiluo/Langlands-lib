import Langlands.Representation.RealReductive.VoganGradingKernel
import Langlands.Representation.RealReductive.VoganCompactEstimate

/-! # Grading estimates along real compact directions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open LieAlgebra Module Zuckerman VoganLieResolution
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
local notation "L" => R.complexLieAlgebra
namespace VoganLieResolution

/-- A commuting anti-fixed element whose anti-fixed centralizer has at most
    one dimension in each of degrees `±p` and no other nonzero degrees. -/
def HasSmallKernel (x : R.kAlgebra) (p : ℝ) : Prop :=
  ∃ H ∈ minusSpace R, ⁅(x : L),H⁆ = 0 ∧ ∀ r : ℝ, r ≠ 0 →
    ∃ D : Submodule ℂ (L), finrank ℂ D ≤ (if |r| = p then 1 else 0) ∧
      ∀ y : L, ⁅(x : L),y⁆ = (r : ℂ) • y → y ∈ minusSpace R → ⁅H,y⁆ = 0 → y ∈ D

variable {x : R.kAlgebra} {p : ℝ}

theorem HasSmallKernel.neg (hk : HasSmallKernel x p) : HasSmallKernel (-x) p := by
  obtain ⟨H,hH,hc,hk⟩ := hk
  refine ⟨H,hH,?_,fun r hr => ?_⟩
  · change ⁅-(x : L),H⁆ = 0
    rw [neg_lie,hc,neg_zero]
  obtain ⟨D,hd,h⟩ := hk (-r) (neg_ne_zero.mpr hr)
  rw [abs_neg] at hd
  refine ⟨D,hd,fun y hy => h y ?_⟩
  change ⁅-(x : L),y⁆ = (r : ℂ) • y at hy
  rw [neg_lie] at hy
  rw [Complex.ofReal_neg,neg_smul,← hy,neg_neg]

theorem HasSmallKernel.multiplicity (hk : HasSmallKernel x p) (r : ℝ) (hr : 0 < r) :
    adMultiplicity x.val r ≤ 2 * adMultiplicity x r + if r = p then 1 else 0 := by
  obtain ⟨H,hH,hc,hk⟩ := hk
  obtain ⟨D,hd,h⟩ := hk r hr.ne'
  rw [abs_of_pos hr] at hd
  exact adMultiplicity_le_of_kernel (x := x) r hc hH hd h

theorem imaginaryCompact_selfAdjoint (X : R.realKAlgebra) :
    R.complexDagger (R.compactTmul Complex.I X).val = (R.compactTmul Complex.I X).val := by
  have hz : R.daggerLie X = -(X : R.lieAlgebra) := Subtype.ext (R.mem_realKAlgebra.mp X.property)
  change R.complexDagger (Complex.I ⊗ₜ[ℝ] X.val) = Complex.I ⊗ₜ[ℝ] X.val
  rw [R.complexDagger_tmul,hz,Complex.conj_I,TensorProduct.neg_tmul,TensorProduct.tmul_neg,neg_neg]

private theorem eigen_real {z y : L} {a : ℂ} (hz : R.complexDagger z = z)
    (hy : y ≠ 0) (he : ⁅z,y⁆ = a • y) : a.im = 0 := by
  have h := R.complexTraceForm_lie_cyclic y (R.complexDagger y) z
  rw [← hz,← R.complexDagger_lie,he,R.complexDagger_smul,map_smul,smul_eq_mul,
    hz,R.complexTraceForm_comm,← R.complexTraceForm_lie_cyclic,he,map_smul,
    LinearMap.smul_apply,smul_eq_mul] at h
  have him := congrArg Complex.im (mul_right_cancel₀ (R.complexTraceForm_complexDagger_ne_zero hy) h)
  rw [Complex.conj_im] at him
  linarith

end VoganLieResolution

namespace VoganCompactType.MeetsGradingBound
variable {μ : VoganCompactType.{u,v,w} R} {p : ℝ} {X : R.realKAlgebra}
  (hm : μ.MeetsGradingBound.{0,0})
include hm

set_option maxHeartbeats 600000 in
theorem eigen_re_le (hd : X.val ∈ derivedSeries ℝ R.lieAlgebra 1) (hp : 0 ≤ p)
    (hk : HasSmallKernel (R.compactTmul Complex.I X) p)
    {v : μ.module.Space} (hv : v ≠ 0) {a : ℂ}
    (he : μ.module.lieAction (R.compactTmul Complex.I X) v = a • v) : a.re ≤ p / 2 := by
  obtain ⟨F,hF⟩ := exists_compactFlag R {X} (by simp)
  let t : F.H := ⟨_,hF X (Set.mem_singleton _) Complex.I⟩
  obtain ⟨S⟩ := F.exists_symmetricWeightBasis
  have hr (i) : (S.weight i t).im = 0 := eigen_real (imaginaryCompact_selfAdjoint X)
    (S.b.ne_zero i) (S.eigen t i)
  have hL := S.realAdBasis t hr
  have hK : IsRealAdBasis (R.compactTmul Complex.I X) F.basis.b
      (fun i => (F.basis.w i t).re) := by
    intro i
    have hi : (F.basis.w i t).im = 0 := hr (.inl i)
    rw [show ((F.basis.w i t).re : ℂ) = F.basis.w i t from Complex.ext rfl hi.symm]
    exact (LieModule.mem_weightSpace _ _).mp (F.basis.mem i) t
  have hd' : (R.compactTmul Complex.I X).val ∈ derivedSeries ℂ (L) 1 := by
    rw [derivedSeries_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem Complex.I hd
  exact (hm _ hd' hK hL v (Submodule.mem_top) hv a he).trans
    (hL.half_sub_le hK hp hk.multiplicity)

theorem abs_eigen_re_le (hd : X.val ∈ derivedSeries ℝ R.lieAlgebra 1) (hp : 0 ≤ p)
    (hk : HasSmallKernel (R.compactTmul Complex.I X) p)
    {v : μ.module.Space} (hv : v ≠ 0) {a : ℂ}
    (he : μ.module.lieAction (R.compactTmul Complex.I X) v = a • v) : |a.re| ≤ p / 2 := by
  refine abs_le.mpr ⟨neg_le.mp ?_,hm.eigen_re_le hd hp hk hv he⟩
  have hneg : R.compactTmul Complex.I (-X) = -R.compactTmul Complex.I X :=
    Subtype.ext (TensorProduct.tmul_neg _ _)
  rw [← Complex.neg_re]
  exact hm.eigen_re_le (X := -X) ((derivedSeries ℝ R.lieAlgebra 1).neg_mem hd) hp
    (hneg.symm ▸ hk.neg) hv (by rw [hneg,map_neg,LinearMap.neg_apply,he,neg_smul])

end VoganCompactType.MeetsGradingBound
end Langlands.RealReductive

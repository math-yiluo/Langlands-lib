import Langlands.Algebra.HarishChandra.ReflectionRootLine
import Langlands.Representation.RealReductive.CompactCartanRegularOrbit
import Langlands.Representation.RealReductive.RealCartanSplitWallTube

/-! # The Weyl orbit restricted to a real root wall -/

set_option autoImplicit false
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed
open private mem_sliceWeightSpace extendOrbitForm from
  Langlands.Representation.RealReductive.CompactCartanRegularOrbit
open private sliceForm_ext from Langlands.Representation.RealReductive.CartanSliceDiscriminant
open private eval_reflection from Langlands.Algebra.HarishChandra.RegularReflectionOrbit

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {α : h →ₗ[ℝ] ℂ}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable (P : R.RealCartanRootTriple h α) (hα : R.IsRealCartanRoot h α)

local notation "H" => R.cartanSliceSubalgebra h
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv h)
local notation "W" => rootReflectionGroup H
local notation "Z" => rankOneRootKernel α
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "C(" x ")" => R.cartanSliceEquiv h ((1 : ℂ) ⊗ₜ[ℝ] x)

/-- The normalized pair in the complex chart obtained from the real triple. -/
def wallReflectionRoot (hα : R.IsRealCartanRoot h α) : ReflectionRoot H where
  root := R.cartanSliceForm h α
  coroot := C(P.coroot)
  two := by
    have he : α P.coroot = 2 := Complex.ext (by simp [P.coroot_value]) (by simp [hα.2])
    simpa using he
  bracket := by
    have hn : ⇑(R.cartanSliceForm h (-α)) = -⇑(R.cartanSliceForm h α) := by
      funext x
      exact LinearMap.congr_fun (map_neg (extendOrbitForm R h) α) x
    rw [← hn]
    refine ⟨_,_,mem_sliceWeightSpace R (tmul_one_positive_mem_rootSpace P hα),
      mem_sliceWeightSpace R (tmul_one_negative_mem_rootSpace P hα),?_⟩
    rw [← LieEquiv.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul,P.bracket]
    rfl

/-- Right reflection of the indices used in the inverse Weyl action. -/
def wallPartner (hα : R.IsRealCartanRoot h α) : Equiv.Perm W :=
  Equiv.mulRight (P.wallReflectionRoot hα).reflection

set_option maxHeartbeats 600000 in
theorem wallPartner_involutive : Function.Involutive (P.wallPartner hα) := by
  intro w
  change w * (P.wallReflectionRoot hα).reflection * (P.wallReflectionRoot hα).reflection = w
  rw [mul_assoc, (P.wallReflectionRoot hα).reflection_mul_self, mul_one]

variable (ν : R.cartanSliceSubalgebra h →ₗ[ℂ] ℂ)

/-- The restriction of each Weyl rate to the common kernel. -/
def wallOrbitWeight (α : h →ₗ[ℝ] ℂ) (ν : H →ₗ[ℂ] ℂ) (w : W) :
    rankOneRootKernel α →ₗ[ℝ] ℂ :=
  (cartanSliceWeylRate e ν w).toLinearMap.comp (rankOneRootKernel α).subtype

/-- The normal exponent, evaluated before taking its real part. -/
def wallNormalExponent (w : W) : ℂ := cartanSliceWeylRate e ν w P.coroot

set_option maxHeartbeats 700000 in
theorem wallNormalExponent_partner (w : W) :
    P.wallNormalExponent ν (P.wallPartner hα w) = -P.wallNormalExponent ν w := by
  let i := P.wallReflectionRoot hα
  change (w * i.reflection).val.symm ν i.coroot = -w.val.symm ν i.coroot
  rw [i.inverse_orbit_mul_reflection]
  exact eval_reflection i _

include hα in
theorem wallNormalExponent_ne_zero (hν : Function.Injective fun w : W => w.val ν) (w : W) :
    P.wallNormalExponent ν w ≠ 0 :=
  (P.wallReflectionRoot hα).inverse_orbit_coroot_ne_zero hν w

private theorem wallReflectionRoot_kernel (z : Z) :
    (P.wallReflectionRoot hα).root C(z.val) = 0 := by
  change R.cartanSliceForm h α C(z.val) = 0
  have hz : α z.val = 0 := Complex.ext z.property (hα.2 z.val)
  simp [hz]

set_option maxHeartbeats 1800000 in
theorem wallOrbitWeight_eq_iff (hh : R.IsThetaStableCartan h)
    (hν : Function.Injective fun w : W => w.val ν) (j k : W) :
    wallOrbitWeight α ν k = wallOrbitWeight α ν j ↔ k = j ∨ k = P.wallPartner hα j := by
  let i := P.wallReflectionRoot hα
  constructor
  · intro he
    let c := (k.val.symm ν i.coroot - j.val.symm ν i.coroot) / 2
    apply i.inverse_orbit_eq_or_mul_reflection (R.isSplitCartan_cartanSliceSubalgebra h hh.1) hν j k c
    apply sliceForm_ext R
    intro x
    obtain ⟨⟨z,t⟩,rfl⟩ := P.splitWallChart.surjective x
    have hz : k.val.symm ν C(z.val) = j.val.symm ν C(z.val) := LinearMap.congr_fun he z
    have hr : i.root C(z.val) = 0 := P.wallReflectionRoot_kernel hα z
    have ht : C(P.splitWallChart (z,t)) = C(z.val) + (t : ℂ) • i.coroot := by
      change C(z.val + t • P.coroot) = C(z.val) + (t : ℂ) • C(P.coroot)
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add]
      rw [← map_smul]
      rfl
    change k.val.symm ν C(P.splitWallChart (z,t)) = (j.val.symm ν + c • i.root) C(P.splitWallChart (z,t))
    simp only [ht,LinearMap.add_apply,LinearMap.smul_apply,map_add,
      map_smul,hr,hz,i.two]
    simp only [smul_eq_mul, c]
    ring
  · rintro (rfl | rfl)
    · rfl
    · apply LinearMap.ext
      intro z
      change (j * i.reflection).val.symm ν C(z.val) = j.val.symm ν C(z.val)
      rw [i.inverse_orbit_mul_reflection, i.reflection_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, show i.root C(z.val) = 0 from P.wallReflectionRoot_kernel hα z,
        smul_zero,sub_zero]

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple

import Langlands.Representation.RealReductive.CayleyLeviGlobalCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesExponentialGerms
import Langlands.Representation.RealReductive.CartanCharacterPullback
import Langlands.Representation.RealReductive.CartanLeviClassGeometry

/-! # Cartan germs of component sums -/
noncomputable section
open Langlands.LinearLieGroup Langlands.Archimedean Filter
open scoped Classical ContDiff Manifold Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.RealReductiveGroup
open private isThetaStableCartan_conj_compact from Langlands.Representation.RealReductive.CartanLeviClassGeometry
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "D" => R.identityComponent
local notation "t₁" => R.identityComponentCartanSubalgebra h

theorem isThetaStableCartan_identityComponentCartanSubalgebra (hh : R.IsThetaStableCartan h) :
    (D).IsThetaStableCartan t₁ := by
  let e := R.lieEquivToIdentityComponent.toLinearEquiv.toLinearMap
  have he : (D).lieCartan.comp e = e.comp R.lieCartan := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rfl
  refine ⟨R.isCartanSubalgebra_identityComponentCartanSubalgebra hh.1, ?_⟩
  change (h.toSubmodule.map e).map (D).lieCartan = h.toSubmodule.map e
  rw [← Submodule.map_comp, he, Submodule.map_comp, hh.2]

/-- The exponential chart of a real Cartan, with values in the identity component. -/
def componentCartanSlice (h : LieSubalgebra ℝ R.lieAlgebra) (X : h) : H :=
  ⟨R.cartanSlice h X, R.exp_mem_connectedComponentOfOne _⟩

variable {R} {Φ : G → ℂ} {ψ : Subgroup.connectedComponentOfOne G → ℂ} {η : R.identityComponent.envelopingCenter →ₐ[ℂ] ℂ}

set_option maxHeartbeats 900000 in
theorem hasExponentialGerm_componentCartanSlice (hψ : (D).HasCartanExponentialGerms ψ η)
    (hh : R.IsThetaStableCartan h) (y : H) (hy : R.IsRegular y.val)
    (hfix : ∀ X ∈ h, R.adjoint y.val X = X) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh.1 (R.componentCharacterPullback η))
      (fun X : h => ψ (y * R.componentCartanSlice h X)) := by
  have ht := R.isThetaStableCartan_identityComponentCartanSubalgebra hh
  have hf : ∀ Y ∈ t₁, (D).adjoint y Y = Y := by
    rintro _ ⟨X,hX,rfl⟩
    apply Subtype.ext
    exact congrArg (fun X : R.lieAlgebra => (X : A)) (hfix X hX)
  let L := (R.identityComponentCartanEquiv h).toLinearEquiv.toLinearMap
  refine (hψ.pullback ht ((R.isRegular_identityComponent_iff y).mpr hy) hf L
    (LinearMap.continuous_of_finiteDimensional L)
    (fun l hl => R.representsCartanCharacter_identityComponent hh.1 hl)).congr ?_
  refine Eventually.of_forall fun X => ?_
  apply congrArg (fun g => ψ (y * g))
  apply Subtype.ext
  exact R.coe_exp_lieEquivToIdentityComponent (X : R.lieAlgebra)

set_option maxHeartbeats 1200000 in
theorem hasExponentialGerm_componentConjugate (hR : R.IsInnerType)
    (hψ : (D).HasCartanExponentialGerms ψ η)
    (hh : R.IsThetaStableCartan h) (y : H) (hy : R.IsRegular y.val)
    (hfix : ∀ X ∈ h, R.adjoint y.val X = X) (r : R.maximalCompact) :
    HasExponentialGerm (R.RepresentsCartanCharacter hh.1 (R.componentCharacterPullback η))
      (fun X : h => ψ ((normalSubgroupConjugation H (r : G)).symm (y * R.componentCartanSlice h X))) := by
  let k := (r : G)⁻¹
  let t := R.conjSubalgebra k h
  let b := normalSubgroupConjugation H (r : G)
  let f := R.cartanConjLieEquiv (show R.conjSubalgebra k h = t from rfl)
  have ht : R.IsThetaStableCartan t := isThetaStableCartan_conj_compact hh r⁻¹
  have hb : (b.symm y : G) = k * (y : G) * k⁻¹ := by
    simp only [b,k,normalSubgroupConjugation_symm_coe,inv_inv]
  have hy' : R.IsRegular (b.symm y : G) := hb.symm ▸ (R.isRegular_mul_mul_inv_iff k _).mpr hy
  have hf : ∀ X ∈ t, R.adjoint (b.symm y : G) X = X := by
    intro X hX
    obtain ⟨Z,hZ⟩ := f.surjective ⟨X,hX⟩
    have he : R.adjoint k Z = X := congrArg Subtype.val hZ
    rw [hb, ← he, R.adjoint_conjugate_apply, hfix _ Z.property]
  have hg := hasExponentialGerm_componentCartanSlice hψ ht (b.symm y) hy' hf
  refine (hg.comp f.toLinearEquiv.toLinearMap (LinearMap.continuous_of_finiteDimensional _)
    (fun _ hl => hl.conj hR hh.1 (show R.conjSubalgebra k h = t from rfl))).congr ?_
  refine Eventually.of_forall fun X => ?_
  change ψ (b.symm y * R.componentCartanSlice t (f X)) = ψ (b.symm (y * R.componentCartanSlice h X))
  apply congrArg ψ
  apply Subtype.ext
  rw [Subgroup.coe_mul, hb]
  change k * y.val * k⁻¹ * R.exp (R.adjoint k X) = _
  unfold b
  rw [R.exp_adjoint_apply, normalSubgroupConjugation_symm_coe, Subgroup.coe_mul]
  change k * y.val * k⁻¹ * (k * R.exp X * k⁻¹) = k * (y.val * R.exp X) * (r : G)
  simp only [k,inv_inv,mul_assoc,mul_inv_cancel_left]

set_option maxHeartbeats 1000000 in
/-- Local vanishing and finite sums of compact conjugates on central translates
preserve the connected exponential germs, with the pulled back central character. -/
theorem HasCentralComponentSum.hasCartanExponentialGerms (hs : R.HasCentralComponentSum Φ ψ)
    (hR : R.IsInnerType) (hψ : (D).HasCartanExponentialGerms ψ η) :
    R.HasCartanExponentialGerms Φ (R.componentCharacterPullback η) := by
  obtain ⟨J,hJ,r,hs⟩ := hs
  intro t ht m hm hfix
  have hc : Tendsto (fun X : t => R.cartanSlice t X) (𝓝 0) (𝓝 1) := by
    have h : Continuous (fun X : t => R.cartanSlice t X) := R.continuous_exp.comp continuous_subtype_val
    simpa only [R.cartanSlice_zero] using h.tendsto 0
  have hmul (g : G) : Tendsto (fun X : t => g * R.cartanSlice t X) (𝓝 0) (𝓝 g) := by
    simpa only [mul_one] using (tendsto_const_nhds (x := g)).mul hc
  rcases hs m hm with hz | ⟨z,hz,hy,a,ha⟩
  · refine (HasExponentialGerm.zero _).congr ?_
    exact ((hmul m).eventually hz).mono fun _ h => h.symm
  let y : H := ⟨z⁻¹ * m,hy⟩
  have he : z * (y : G) = m := mul_inv_cancel_left z m
  have hy' : R.IsRegular (y : G) := (R.isRegular_mul_iff_of_mem_center hz _).mp (he.symm ▸ hm)
  have hf : ∀ X ∈ t, R.adjoint (y : G) X = X := by
    rw [← R.adjoint_mul_of_mem_center hz, he]
    exact hfix
  have hsum := HasExponentialGerm.sum Finset.univ (fun j _ =>
    hasExponentialGerm_componentConjugate hR hψ ht y hy' hf (r j))
  refine (hsum.const_mul a).congr ?_
  filter_upwards [(hmul y.val).eventually (R.isOpen_regularSet.eventually_mem hy')] with X hx
  have h := ha (y * R.componentCartanSlice t X) hx
  rw [Subgroup.coe_mul, ← mul_assoc, he] at h
  exact h.symm

end Langlands.RealReductive.RealReductiveGroup

import Langlands.Endoscopy.Weighted.LeviPinningSquare
import Langlands.Endoscopy.Weighted.WeilCoverQuotient

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Principal GeometricIntegralForms LatticeExponential Multiplicative
open scoped _root_.CategoryTheory.MonObj
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

namespace WeilTorus
variable {W L H U X Y : Type} [Group W] [Group L] [Group H] [CommGroup U]
  [MulDistribMulAction W L] [MulDistribMulAction W H]
  [AddCommGroup X] [AddCommGroup Y] {D₁ : TorusComplex W U (Dual Y)}
  {ρ : L →* H} (Z : WeilTorus D₁ ρ) (g : X →+ Y)

/-- Root groups of the dual Levi inside the ambient adjoint group. The weights
are the images of the coroots of the original Levi. -/
structure DualRootGroups where
  I : Type
  root : I → X
  spans : AddSubgroup.closure (Set.range root) = ⊤
  u : I → ℂ → H
  faithful : ∀ i, Function.Injective (u i)
  weight : ∀ v i z, Z.ad v * u i z =
    u i ((v (ofAdd (g (root i))) : ℂ) * z) * Z.ad v
  generates : Subgroup.closure (Set.range Z.ad ∪ Set.range (fun p : I × ℂ => u p.1 p.2)) = ⊤
  maximal : Subgroup.centralizer (Set.range Z.ad) ≤ Z.ad.range

namespace DualRootGroups
variable {Z g} (A : Z.DualRootGroups g)
include A

theorem central_iff (v : Dual Y) : Z.ad v ∈ Subgroup.center H ↔ dualMap g v = 1 := by
  constructor
  · intro hv
    have h : ∀ x ∈ AddSubgroup.closure (Set.range A.root), dualMap g v (ofAdd x) = 1 := by
      intro x hx
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        have e := A.weight v i 1
        rw [mul_one, ← Subgroup.mem_center_iff.mp hv (A.u i 1)] at e
        exact Units.ext (A.faithful i (mul_right_cancel e)).symm
      | zero => exact map_one _
      | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
      | neg x _ hx => rw [ofAdd_neg, map_inv, hx, inv_one]
    exact MonoidHom.ext fun x => h x.toAdd (by rw [A.spans]; exact AddSubgroup.mem_top _)
  · intro hv
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← A.generates,
      Subgroup.centralizer_closure]
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ (⟨w,rfl⟩ | ⟨⟨i,z⟩,rfl⟩)
    · rw [← map_mul, mul_comm w, map_mul]
    · have e := DFunLike.congr_fun hv (ofAdd (A.root i))
      change v (ofAdd (g (A.root i))) = 1 at e
      change A.u i z * Z.ad v = Z.ad v * A.u i z
      rw [A.weight, e, Units.val_one, one_mul]

theorem removed_eq_center {D : TorusComplex W U (Dual X)} (e : D₁.Map D)
    (he : e.f₁ = dualMap g) : Z.removed e = Subgroup.center H := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    apply (A.central_iff v).mpr
    rw [← he]
    exact hv
  · intro z hz
    obtain ⟨v,rfl⟩ := A.maximal (Subgroup.center_le_centralizer _ hz)
    refine ⟨v,?_,rfl⟩
    change e.f₁ v = 1
    rw [he]
    exact (A.central_iff v).mp hz

end DualRootGroups
end WeilTorus

namespace LeviPinningSquare
variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))}
  {a : AlgebraicFundamentalGroup.Choice F M} {b : AlgebraicFundamentalGroup.Choice F G}
  {f : M ⟶ G} (R : LeviPinningSquare a b f)
  {V : CommGroupScheme (Spec (CommRingCat.of F))} {d : b.torus ⟶ V}
  {W L H : Type} [Group W] [TopologicalSpace W] [Group L] [Group H]
  [MulDistribMulAction W L] [MulDistribMulAction W H]
  {π : W →* (K ≃ₐ[F] K)} {ρ : L →* H}
  (Z : WeilTorus ((lattices π (b.scToTorus ≫ d)).dual continuousDual) ρ)

/-- Pass to the adjoint dual Levi, keeping the group of the two Weil lifts. -/
def dualQuotient (A : Z.DualRootGroups (post F K R.torus)) :
    Z.CoverQuotient (R.dual K d π) := by
  have h := A.removed_eq_center (R.dual K d π) rfl
  letI : (Z.removed (R.dual K d π)).Normal := h.symm ▸ inferInstanceAs (Subgroup.center H).Normal
  apply WeilTorus.CoverQuotient.ofNormal Z _ (R.dual_same K d π) (R.dual_onto K d π)
  rw [h]
  exact Subgroup.map_center_eq Z.θ

end LeviPinningSquare
end Langlands.Endoscopy.Weighted

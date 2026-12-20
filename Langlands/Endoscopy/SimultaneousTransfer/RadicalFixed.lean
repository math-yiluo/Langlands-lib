import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.GroupScheme.Torus.UnipotentHomNonsplit
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Unipotent.CharZeroConnectedProof
import Langlands.GroupScheme.UnipotentClosedSubgroupProof

/-! # Fixed points on the unipotent radical of a twisted Levi -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

/-- Triviality of the fixed functor on the radical at a toral Levi point. -/
def RadicalFixedStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M}
    (L : LeviCoordinates α β) (y : rationalPoints M), L.Toral y →
    ∀ {S : Over (Spec (CommRingCat.of F))} (x : S ⟶ L.U.X),
      x ≫ (L.action y).hom.hom.hom = x → x = 1

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] {α : G ≅ G} {β : M ≅ M}
  (L : LeviCoordinates α β) (y : rationalPoints M) (hy : L.Toral y)
include hy

/-- The fixed unipotent subgroup in a toral neutral centralizer is trivial. -/
theorem LeviCoordinates.fixed_eq_one
    {S : Over (Spec (CommRingCat.of F))} (x : S ⟶ L.U.X)
    (hx : x ≫ (L.action y).hom.hom.hom = x) : x = 1 := by
  obtain ⟨Z, hZ⟩ := hy.2
  obtain ⟨H, j, hj, hc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (L.action y).hom
  have hu : IsUnipotent H := unipotentClosedSubgroup F L.U H j hc L.unipotent.1.isUnipotent
  let : IsAffineHom H.X.hom := hc.isAffineHom
  let : ConnectedSpace H.X.left := charZeroUnipotentConnected F H hc.isAffineHom
    hc.locallyOfFiniteType hu
  let i := L.radical ≫ L.incl
  have hi : IsClosedSubgroup i := L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  let : Mono i.hom.hom := hi.mono_overHom
  let : Mono (j ≫ i).hom.hom := (hc.comp hi).mono_overHom
  let : Mono Z.i.hom.hom := Z.represents.1
  have hm : j ≫ (L.action y).hom = j :=
    (range_le_endomorphismFixedSubgroup_iff _ j).mp hj.2.le
  have hs : SubgroupFunctor.range (j ≫ i) ≤ SubgroupFunctor.range Z.i := by
    rw [Z.represents.2, range_le_endomorphismFixedSubgroup_iff]
    change (j ≫ L.radical ≫ L.incl) ≫ _ = _
    rw [Category.assoc, ← L.square, ← Category.assoc, hm]
  let f := SubgroupFunctor.factorOfRangeLE hs
  have hf : f ≫ Z.i = j ≫ i := SubgroupFunctor.factorOfRangeLE_comp hs
  have hz : f = 0 := by
    rw [← IdentityComponent.factor_identityComponentι Z.Z f,
      hu.hom_eq_zero_of_isTorus hZ (IdentityComponent.factor Z.Z f), zero_comp]
  rw [hz, zero_comp] at hf
  have hmem : x ∈ (SubgroupFunctor.range j).carrier S := by rw [hj.2]; exact hx
  obtain ⟨w, rfl⟩ := SubgroupFunctor.mem_range.mp hmem
  apply (cancel_mono i.hom.hom).mp
  rw [Category.assoc, ← Grp.comp_hom_hom, ← hf, MonObj.one_comp]
  exact MonObj.comp_one w

/-- Infinitesimal fixed points vanish by specializing to the dual numbers. -/
theorem LeviCoordinates.lie_fixed_eq_zero (x : Additive (lieKernel L.U F))
    (hx : Lie.targetMapLinear (L.action y).hom F x = x) : x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact L.fixed_eq_one y hy _ (congrArg (fun z => z.toMul.val) hx)

omit hy in
theorem radicalFixed : RadicalFixedStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ α β L y hy
  exact fun x hx => L.fixed_eq_one y hy x hx

end Langlands.Endoscopy.SimultaneousTransfer

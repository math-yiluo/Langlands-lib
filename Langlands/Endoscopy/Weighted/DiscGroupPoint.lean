import Langlands.Endoscopy.Weighted.LaurentExpansionSquare
import Langlands.Endoscopy.Weighted.LieLatticePoint

/-! # Comparing generic group points on a changed disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted.CompletedLoops
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
  {B L : Type u} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra R B] [Algebra F L] [Algebra R L] [IsScalarTower R B L] [IsScalarTower R F L]

/-- Projection of a generic point in a base changed model to the original model. -/
theorem groupPoint_fst (g : rationalPoints (baseChanged F L G)) :
    (groupPoint (M.baseChange B L) g).left ≫ pullback.fst M.group.X.hom (Spec.algebraMap R B) =
      (baseChangeCoeffEquiv F L G g).left ≫ intoModel M.genericIso.symm := by
  have hi : (M.baseChangeGenericIso B L).inv.hom.hom.left ≫
      (M.baseChangeGenericIso B L).hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) (M.baseChangeGenericIso B L).inv_hom_id
  rw [groupPoint_left, intoModel, baseChangeCoeffEquiv_left]
  change (g.left ≫ (M.baseChangeGenericIso B L).inv.hom.hom.left ≫
    pullback.fst (pullback.snd M.group.X.hom (Spec.algebraMap R B)) (Spec.algebraMap B L)) ≫
      _ = _
  rw [Category.assoc, Category.assoc, ← M.baseChangeGenericIso_hom_fst B L,
    ← Category.assoc (M.baseChangeGenericIso B L).inv.hom.hom.left, hi, Category.id_comp]
  rfl

variable {A E : Type u} [CommRing A] [Field E] [Algebra A E]
  (s : DiscSquare A E B L) {U : Over (Spec (.of A))}
  (m : U.left ⟶ M.group.X.left)
  (hm : m ≫ M.group.X.hom = U.hom ≫ s.disc.hom ≫ Spec.algebraMap R B)

/-- Lift the comparison with the original model to the model over the new disc. -/
def modelLift : (Over.map s.disc.hom).obj U ⟶ (M.baseChange B L).group.X :=
  Over.homMk (pullback.lift m (U.hom ≫ s.disc.hom) (hm.trans (Category.assoc _ _ _).symm))
    (pullback.lift_snd _ _ _)

theorem modelLift_fst : (modelLift M s m hm).left ≫
    pullback.fst M.group.X.hom (Spec.algebraMap R B) = m := pullback.lift_fst _ _ _

/-- Test the generic point identity by projecting to the original model. -/
theorem modelLift_point (g : rationalPoints (baseChanged F L G)) (p : ringTest A E ⟶ U)
    (hp : p.left ≫ m = s.puncture.hom ≫ (baseChangeCoeffEquiv F L G g).left ≫
      intoModel M.genericIso.symm) :
    (Over.map s.disc.hom).map p ≫ modelLift M s m hm =
      s.overPuncture.hom ≫ groupPoint (M.baseChange B L) g := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
      modelLift_fst, groupPoint_fst]
    exact hp
  · exact (Over.w _).trans (Over.w _).symm

section Expansion
variable {S K : Type u} [CommRing S] [Field K] [Algebra S F] [Algebra S K] [Algebra F K]
    [IsScalarTower S F K] {H : GroupScheme (Spec (.of S))}
    (i : G ≅ (baseChange (Spec.algebraMap S F)).obj H)
    (j : H.X.left ⟶ M.group.X.left) (hj : intoModel i ≫ j = intoModel M.genericIso.symm)
    (e : L ≃ₐ[F] K)

include hj in
omit [Algebra R L] [IsScalarTower R F L] in
/-- Read a transported point in the original integral model using the
comparison on the generic schemes. -/
theorem genericPoints_model (g : rationalPoints (baseChanged F L G)) :
    (genericPoints i K (rationalTransport G e g)).left ≫ j =
      Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ (baseChangeCoeffEquiv F L G g).left ≫
        intoModel M.genericIso.symm := by
  rw [genericPoints_left, rationalTransport_coeff, ← hj]
  change ((Lie.affineMap G e.toAlgHom (baseChangeCoeffEquiv F L G g)).left ≫ intoModel i) ≫ j = _
  rw [Lie.affineMap_apply, Over.comp_left]
  simp only [Category.assoc]
  rfl
end Expansion

end Langlands.Endoscopy.Weighted.CompletedLoops

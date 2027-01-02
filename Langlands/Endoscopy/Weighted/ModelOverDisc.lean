import Langlands.Endoscopy.Weighted.DiscGroupPoint
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # Recovering compatibility with the disc from the generic model square -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Endoscopy.Weighted.CompletedLoops

section
variable {R F : Type u} [CommRing R] [Field F] [Algebra R F]
  {G : GroupScheme (Spec (.of F))} {H : GroupScheme (Spec (.of R))}
  (i : G ≅ (baseChange (Spec.algebraMap R F)).obj H)

theorem intoModel_over : intoModel i ≫ H.X.hom = G.X.hom ≫ Spec.algebraMap R F := by
  rw [intoModel, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ Spec.algebraMap R F) (Over.w i.hom.hom.hom)

variable [IsDomain R] [IsFractionRing R F] [Flat H.X.hom]

theorem intoModel_ext {T : Scheme.{u}} [IsAffine T] {f g : H.X.left ⟶ T}
    (h : intoModel i ≫ f = intoModel i ≫ g) : f = g := by
  refine AlgebraicGeometry.ext_of_isSchemeTheoreticallyDominant (terminal.from T) (terminal.hom_ext _ _)
    (pullback.fst H.X.hom (Spec.algebraMap R F)) ?_
  have hi : i.inv.hom.hom.left ≫ i.hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) i.inv_hom_id
  have := congrArg (i.inv.hom.hom.left ≫ ·) h
  simp only [intoModel, ← Category.assoc, hi, Category.id_comp] at this
  exact this
end

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
  {S : Type u} [CommRing S] [IsDomain S] [Algebra S F] [IsFractionRing S F]
  {H : GroupScheme (Spec (.of S))} [Flat H.X.hom]
  (i : G ≅ (baseChange (Spec.algebraMap S F)).obj H)
  (j : H.X.left ⟶ M.group.X.left) (hj : intoModel i ≫ j = intoModel M.genericIso.symm)
  (t : Spec (.of S) ⟶ Spec (.of R)) (ht : Spec.algebraMap S F ≫ t = Spec.algebraMap R F)

include hj ht in
/-- A comparison of flat charts on the same generic group is over the
specified disc map as soon as its generic square commutes. -/
theorem model_over : j ≫ M.group.X.hom = H.X.hom ≫ t := by
  apply intoModel_ext i
  rw [← Category.assoc, hj, intoModel_over, ← Category.assoc, intoModel_over,
    Category.assoc, ht]

variable {B L : Type u} [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra R B] [Algebra F L] [Algebra R L] [IsScalarTower R B L] [IsScalarTower R F L]
  {A E : Type u} [CommRing A] [IsDomain A] [Field E] [Algebra A E] [IsFractionRing A E]
  (s : DiscSquare A E B L) (r : Spec (.of A) ⟶ Spec (.of S))
  (hr : Spec.algebraMap A E ≫ r = (s.puncture.hom ≫ Spec.algebraMap F L) ≫ Spec.algebraMap S F)

include ht hr in
omit [IsDomain S] [IsFractionRing S F] [IsDomain R] [IsFractionRing R F]
  [IsDomain B] [IsFractionRing B L] in
theorem disc_over : r ≫ t = s.disc.hom ≫ Spec.algebraMap R B := by
  refine AlgebraicGeometry.ext_of_isSchemeTheoreticallyDominant (terminal.from (Spec (.of R))) (terminal.hom_ext _ _)
    (Spec.algebraMap A E) ?_
  rw [← Category.assoc, hr, Category.assoc, ht, ← Category.assoc, s.comm,
    Category.assoc, Category.assoc]
  refine congrArg (s.puncture.hom ≫ ·) ?_
  rw [Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a : 2
  exact (IsScalarTower.algebraMap_apply R F L a).symm.trans (IsScalarTower.algebraMap_apply R B L a)

variable {U : Over (Spec (.of A))} (p : (Over.map r).obj U ⟶ H.X)

include hj ht hr in
omit [IsDomain B] [IsFractionRing B L] in
theorem comparison_over : (p.left ≫ j) ≫ M.group.X.hom = U.hom ≫ s.disc.hom ≫ Spec.algebraMap R B := by
  rw [Category.assoc, model_over M i j hj t ht, ← Category.assoc, Over.w]
  change (U.hom ≫ r) ≫ t = _
  rw [Category.assoc, disc_over t ht s r hr]

/-- Lift the composite of a disc projection and the original model comparison. -/
def changedModel : (Over.map s.disc.hom).obj U ⟶ (M.baseChange B L).group.X :=
  modelLift M s (p.left ≫ j) (comparison_over M i j hj t ht s r hr p)

theorem changedModel_point (g : rationalPoints (baseChanged F L G)) (a : ringTest A E ⟶ U)
    (ha : (a.left ≫ p.left) ≫ j = s.puncture.hom ≫ (baseChangeCoeffEquiv F L G g).left ≫
      intoModel M.genericIso.symm) :
    (Over.map s.disc.hom).map a ≫ changedModel M i j hj t ht s r hr p =
      s.overPuncture.hom ≫ groupPoint (M.baseChange B L) g :=
  modelLift_point M s _ _ g a ((Category.assoc _ _ _).symm.trans ha)

end Langlands.Endoscopy.Weighted.CompletedLoops

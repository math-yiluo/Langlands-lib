import Langlands.Endoscopy.Weighted.LaurentModelLift
import Langlands.Endoscopy.Weighted.SpringerLieComparison

/-! # Group and field comparisons on the same disc square -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPointComparison
open Langlands.Ngo.Hitchin.DiscLoop Langlands.AlgebraicGeometry.PointTopology
open ValuativeRel
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 180000

namespace Langlands.Endoscopy.Weighted.CompletedLoops
open scoped RationalLie

variable {k : Type u} [Field k]
local notation "S₀" => PowerSeries k
local notation "E₀" => LaurentSeries k
local notation "A₀" => selfTest (CommRingCat.of k)

section
variable {F : Type u} [Field F] [ValuativeRel F]
  {G : GroupScheme (Spec (.of F))} (M : IntegralModel ↥𝒪[F] F G)
  {U : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of k))))}
  (p : rationalPoints G ≃* (loop U).obj (selfTest (CommRingCat.of k)))

/-- The group comparison with a prescribed map on generic points. -/
structure LoopModelComparison where
  square : DiscSquare S₀ E₀ ↥𝒪[F] F
  ambient : (Over.map square.disc.hom).obj U.X ⟶ M.group.X
  point : ∀ g, (p g).left ≫ ambient.left = square.puncture.hom ≫ (groupPoint M g).left

namespace LoopModelComparison
variable {M p} (C : LoopModelComparison M p)

/-- The corrected puncture as an isomorphism over the model base. -/
def punct : (Over.map C.square.disc.hom).obj (puncturedSpec A₀) ≅ ringTest ↥𝒪[F] F :=
  Over.isoMk C.square.puncture (by
    change _ = (puncturedSpec A₀).hom ≫ C.square.disc.hom
    rw [← Over.w (puncture A₀), Category.assoc, selfTest_comp]
    exact C.square.comm.symm)

variable [IsAffineHom G.X.hom] (D : SpringerDatum U) (x : RationalLie.Space G)

/-- A universally closed equivariant comparison carrying the framed section
on the puncture to the prescribed Lie vector. -/
structure Fields where
  map : (Over.map C.square.disc.hom).obj D.V ⟶ Lie.vectorScheme M.group
  closed : UniversallyClosed map.left
  action : ∀ {T : Over (Spec (.of S₀))} (g : T ⟶ U.X) (v : T ⟶ D.V),
    (Over.map C.square.disc.hom).map (SchemeAction.act (H := U) D.action g v) ≫ map =
      (Lie.vectorActions M.group).adjointAction.act
        ((Over.map C.square.disc.hom).map g ≫ C.ambient) ((Over.map C.square.disc.hom).map v ≫ map)
  reference : (toUnit (puncturedSpec A₀) ≫ D.gamma).left ≫ map.left =
    C.square.puncture.hom ≫ (liePoint M x).left

/-- Assemble the group and field comparisons. -/
def springer (m : C.Fields D x) : SpringerLieComparison D M p x where
  disc := C.square.disc
  punct := C.punct
  ambient := C.ambient
  fields := m.map
  closed := m.closed
  action := m.action
  point g := Over.OverMorphism.ext (C.point g)
  reference := Over.OverMorphism.ext m.reference

end LoopModelComparison
end

section
attribute [local instance] Langlands.LocalField.Laurent.valuativeRel
  Langlands.Henniart.Laumon.laurentSeriesAlgebra seriesTower
variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω]
  (d : DiscSquare (PowerSeries k) (LaurentSeries k) (PowerSeries Ω) (LaurentSeries Ω))
  {L : Type u} [Field L] [Algebra (LaurentSeries K) L] [ValuativeRel L]
  [ValuativeExtension (LaurentSeries K) L]
  (e : L ≃ₐ[LaurentSeries K] LaurentSeries Ω)
  (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[LaurentSeries Ω] (LaurentSeries Ω)) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L))
  {G : GroupScheme (Spec (.of (LaurentSeries K)))}
  (M : IntegralModel ↥𝒪[LaurentSeries K] (LaurentSeries K) G)
  {H : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))}
  [Flat H.X.hom]
  (i : G ≅ (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj H)
  (j : H.X.left ⟶ M.group.X.left) (hj : intoModel i ≫ j = intoModel M.genericIso.symm)
  {U : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of k))))}
  (r : (Over.map (d.disc.hom ≫ Spec.algebraMap (PowerSeries K) (PowerSeries Ω))).obj U.X ⟶ H.X)
  (p : rationalPoints (baseChanged (LaurentSeries K) L G) ≃* (loop U).obj (selfTest (CommRingCat.of k)))
  (hp : ∀ g, (p g).left ≫ r.left = d.puncture.hom ≫ (branchPoints K Ω i e g).left)

/-- A Laurent expansion and a compatible projection of disc groups determine
all the group data in the comparison of the Springer tests. -/
def LoopModelComparison.ofLaurent : LoopModelComparison (M.baseChangeValued L) p where
  square := d.trans (expansionSquare Ω e.toRingEquiv he)
  ambient := laurentModel K Ω d e he M i j hj r
  point g := by
    let a : ringTest S₀ E₀ ⟶ U.X := Over.homMk (p g).left (by
      refine (Over.w (p g)).trans ((Over.w (puncture A₀)).symm.trans ?_)
      have ht := selfTest_comp (k := CommRingCat.of k) (𝟙 (Spec (.of S₀)))
      rw [Category.comp_id] at ht
      rw [ht]
      exact Category.comp_id (puncture A₀).left)
    exact congrArg Over.Hom.left (laurentModel_point K Ω d e he M i j hj r g a (hp g))

end
end Langlands.Endoscopy.Weighted.CompletedLoops

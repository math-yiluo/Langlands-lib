import Langlands.Endoscopy.Weighted.LieLatticePoint
import Langlands.GroupScheme.Loop.SpringerCriterion
import Langlands.Ngo.Hitchin.DiscSectionModel

/-! # Comparing the Springer extension condition with a Lie lattice -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.Ngo.Hitchin.DiscLoop
open Langlands.AlgebraicGeometry.PointTopology ValuativeRel
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Langlands.Endoscopy.Weighted.CompletedLoops
open scoped RationalLie

section
variable {R S E F : Type u} [CommRing R] [CommRing S] [Field E] [Field F]
  [Algebra R E] [Algebra S F] {X : Scheme.{u}}

theorem extends_square (r : Spec (.of R) ≅ Spec (.of S)) (s : Spec (.of E) ≅ Spec (.of F))
    (h : Spec.algebraMap R E ≫ r.hom = s.hom ≫ Spec.algebraMap S F)
    (z : Spec (.of F) ⟶ X) : Extends R (E := E) (s.hom ≫ z) ↔ Extends S (E := F) z := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨r.inv ≫ y, ?_⟩
    apply (cancel_epi s.hom).mp
    rw [← Category.assoc, ← h, Category.assoc, r.hom_inv_id_assoc, hy]
  · rintro ⟨y, rfl⟩
    exact ⟨r.hom ≫ y, by rw [← Category.assoc, h, Category.assoc]⟩
end

/-- Translate the reference field on the punctured disc. -/
def translateField {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
    {U : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    (D : SpringerDatum U) (g : (loop U).obj A) : puncturedSpec A ⟶ D.V :=
  SchemeAction.act (H := U) D.action g (toUnit (puncturedSpec A) ≫ D.gamma)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {U : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of k))))}
  (D : SpringerDatum (k := CommRingCat.of k) U)

local notation "A₀" => CommAlgCat.of k K

theorem integralOrbit_iff_extends (g : (loop U).obj A₀) :
    D.IntegralOrbit g ↔ Extends (PowerSeries K) (E := LaurentSeries K)
      (translateField D g⁻¹).left := by
  let : IsScalarTower (PowerSeries k) (PowerSeries K) (LaurentSeries K) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (extends_iff (PowerSeries K) (R := PowerSeries k) (E := LaurentSeries K) (Z := D.V)
    (translateField D g⁻¹)).symm
end

variable {k F : Type u} [Field k] [Field F] [ValuativeRel F]
  {U : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of k))))}
  (D : SpringerDatum (k := CommRingCat.of k) U)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (M : IntegralModel ↥𝒪[F] F G)

local notation "A₀" => selfTest (CommRingCat.of k)

/-- A comparison over isomorphic discs. The map from the space of fields
may for instance be the closed immersion of a characteristic fibre. -/
structure SpringerLieComparison (p : rationalPoints G ≃* (loop U).obj A₀)
    (x : RationalLie.Space G) where
  disc : Spec (.of (PowerSeries k)) ≅ Spec (.of ↥𝒪[F])
  punct : (Over.map disc.hom).obj (puncturedSpec A₀) ≅ ringTest ↥𝒪[F] F
  ambient : (Over.map disc.hom).obj U.X ⟶ M.group.X
  fields : (Over.map disc.hom).obj D.V ⟶ Lie.vectorScheme M.group
  closed : UniversallyClosed fields.left
  action : ∀ {T : Over (Spec (.of (PowerSeries k)))} (g : T ⟶ U.X) (v : T ⟶ D.V),
    (Over.map disc.hom).map (SchemeAction.act (H := U) D.action g v) ≫ fields =
      (Lie.vectorActions M.group).adjointAction.act
        ((Over.map disc.hom).map g ≫ ambient) ((Over.map disc.hom).map v ≫ fields)
  point : ∀ g, (Over.map disc.hom).map (p g) ≫ ambient = punct.hom ≫ groupPoint M g
  reference : (Over.map disc.hom).map (toUnit (puncturedSpec A₀) ≫ D.gamma) ≫ fields =
    punct.hom ≫ liePoint M x

namespace SpringerLieComparison
variable {D M} {p : rationalPoints G ≃* (loop U).obj (selfTest (CommRingCat.of k))}
  {x : RationalLie.Space G}
  (C : SpringerLieComparison D M p x)

theorem square : Spec.algebraMap (PowerSeries k) (LaurentSeries k) ≫ C.disc.hom =
    C.punct.hom.left ≫ Spec.algebraMap ↥𝒪[F] F := by
  refine Eq.trans ?_ (Over.w C.punct.hom).symm
  change _ = (puncturedSpec A₀).hom ≫ C.disc.hom
  rw [← Over.w (puncture A₀), Category.assoc, selfTest_comp]
  rfl

theorem translate (g : rationalPoints G) :
    (translateField D (p g)).left ≫ C.fields.left =
      C.punct.hom.left ≫ (liePoint M (g • x)).left := by
  change ((Over.map C.disc.hom).map (SchemeAction.act (H := U) D.action (p g)
    (toUnit (puncturedSpec A₀) ≫ D.gamma)) ≫ C.fields).left =
      (C.punct.hom ≫ liePoint M (g • x)).left
  rw [C.action, C.point, C.reference, liePoint_smul, SchemeAction.naturality]

include C in
theorem integral_iff (g : rationalPoints G) :
    D.IntegralOrbit (p g) ↔ g⁻¹ • x ∈ RationalLie.lattice M := by
  let := C.closed
  rw [integralOrbit_iff_extends, ← map_inv p, ← extends_comp _ C.fields.left,
    C.translate, lattice_iff_extends]
  exact extends_square (E := LaurentSeries k) (F := F) C.disc
    ((Over.forget _).mapIso C.punct) C.square _

end SpringerLieComparison
end Langlands.Endoscopy.Weighted.CompletedLoops

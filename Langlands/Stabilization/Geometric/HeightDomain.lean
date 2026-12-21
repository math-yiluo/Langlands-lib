import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.Global.AdelicCharacterLog

/-! # The height condition for tests with central character -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-- A local component point expressed in the coefficient model of the completion. -/
def ComponentLocalization.toPlacePoints {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    D.points →* PlaceGroupPoints F C.G v :=
  (C.G.affinePointMap (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom)).comp
    ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).toMonoidHom.comp
      (rationalPoints.map l.iso.inv))

namespace GlobalKGroup

open AdelicGroupPoints

variable (G : GlobalKGroup F)

/-- The logarithmic height of a point inserted at one place. -/
def localHeight (i : G.Index) (v : Place F) :
    ((G.localGroup v).component ((G.localization v).index i)).points →*
      Multiplicative (RealCharacterDual F (G.component i).G) :=
  letI := (G.component i).reductive.isAffineHom
  letI := isAffine_of_isAffineHom (G.component i).G.X.hom
  (characterLogHom F (G.component i).G).toMonoidHom.comp
    ((ofPlace F (G.component i).G v).comp
      ((G.localization v).component i).toPlacePoints)

/-- The sum of local heights, written in multiplicative notation. -/
def height (V : Finset (Place F)) (i : G.Index) :
    G.ComponentPoints V (G.indices V i) →*
      Multiplicative (RealCharacterDual F (G.component i).G) where
  toFun x := ∏ v : V, G.localHeight i v.val (x v)
  map_one' := Finset.prod_eq_one fun v _ => (G.localHeight i v.val).map_one
  map_mul' x y := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => (G.localHeight i v.val).map_mul (x v) (y v)

end GlobalKGroup

namespace GlobalCentralTorus

open AdelicGroupPoints

variable (Z : GlobalCentralTorus G)

/-- The image of the real character dual of the central torus. -/
def heightImage (i : G.Index) : Subgroup (Multiplicative (RealCharacterDual F (G.component i).G)) :=
  AddSubgroup.toSubgroup
    (LinearMap.range (realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i))).toAddSubgroup

/-- The condition on the component labelled by a global index. -/
def componentDomain (V : Finset (Place F)) (i : G.Index) :
    Subgroup (G.ComponentPoints V (G.indices V i)) :=
  (Z.heightImage i).comap (G.height V i)

/-- `G_V^Z` on a tuple of local components, using the unique global lift
when `V` contains the archimedean places. -/
def domain (V : Finset (Place F)) (j : G.Indices V) : Subgroup (G.ComponentPoints V j) :=
  let h : ∃ i, G.indices V i = j := G.onto V j
  h.choose_spec ▸ Z.componentDomain V h.choose

/-- Adelic points in the same height range. -/
def adelicDomain (i : G.Index) : Subgroup (AdelicGroupPoints F (G.component i).G) :=
  (Z.heightImage i).comap (characterLogHom F (G.component i).G).toMonoidHom

/-- All components of the finite-place-set domain. -/
abbrev Domain (V : Finset (Place F)) := Σ j, Z.domain V j

/-- All components of the adelic domain. -/
abbrev AdelicDomain := Σ i, Z.adelicDomain i

end GlobalCentralTorus

end Langlands.Stabilization.Geometric

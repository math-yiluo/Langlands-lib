import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Images of bounded rational unipotent sections under homomorphisms -/

noncomputable section

universe u

open _root_.AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.Geometric

set_option backward.isDefEq.respectTransparency false

section Field

variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {C C' : Component F} {D D' : Component K}

theorem Component.continuous_onPoints [TopologicalSpace F] (f : C.G ⟶ C'.G) :
    letI := C.pointTopology
    letI := C'.pointTopology
    Continuous (rationalPoints.map f) := by
  let := C.reductive.isAffineHom
  let := C'.reductive.isAffineHom
  let := isAffine_of_isAffineHom C.G.X.hom
  let := isAffine_of_isAffineHom C'.G.X.hom
  exact continuous_rationalPointMap F f.hom.hom

variable (l : ComponentLocalization C D) (m : ComponentLocalization C' D')

/-- Change the ground field and use the given identifications of both local groups. -/
def ComponentLocalization.mapHom (f : C.G ⟶ C'.G) : D.G ⟶ D'.G :=
  l.iso.inv ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map f ≫ m.iso.hom

theorem ComponentLocalization.mapHom_onPoints (f : C.G ⟶ C'.G) (x : C.points) :
    rationalPoints.map (l.mapHom m f) (l.onPoints x) = m.onPoints (rationalPoints.map f x) := by
  unfold ComponentLocalization.onPoints
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, rationalExtend_map]
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    ComponentLocalization.mapHom, Iso.hom_inv_id_assoc]

end Field

variable {F : Type u} [Field F] [NumberField F] {G H : GlobalKGroup F}
    {i : G.Index} {j : H.Index} {S : Finset (Place F)}

theorem GlobalKGroup.BoundedOutside.map (f : (G.component i).G ⟶ (H.component j).G)
    {x : (G.component i).points} (hx : G.BoundedOutside S i x) :
    H.BoundedOutside S j (rationalPoints.map f x) := by
  intro v hv
  obtain ⟨U, hc, hu⟩ := hx v hv
  let l := (G.localization v).component i
  let m := (H.localization v).component j
  let := ((G.localGroup v).component ((G.localization v).index i)).pointTopology
  let := ((H.localGroup v).component ((H.localization v).index j)).pointTopology
  exact ⟨U.map (rationalPoints.map (l.mapHom m f)),
    hc.image (Component.continuous_onPoints (l.mapHom m f)),
    l.onPoints x, hu, l.mapHom_onPoints m f x⟩

/-- The orbit of the image of the specified representative, with an independently
chosen target character. No choice of a map on distribution spaces is needed. -/
def Descent.RationalOrbit.unipotentImage {Z : GlobalCentralTorus H} (ζ : Z.Character)
    (hS : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (f : (G.component i).G ⟶ (H.component j).G) (x : (G.component i).points)
    (hx : (G.component i).Unipotent x)
    (hl : ∀ v : S, ((G.localGroup v.val).component (G.indices S i v)).Unipotent
      (G.rationalAt S i x v)) (hb : G.BoundedOutside S i x) : Descent.RationalOrbit ζ S :=
  .ofUnipotent ζ hS j (rationalPoints.map f x) (hx.map f) (fun v => by
    let l := (G.localization v.val).component i
    let m := (H.localization v.val).component j
    change ((H.localGroup v.val).component ((H.localization v.val).index j)).Unipotent
      (m.onPoints (rationalPoints.map f x))
    rw [← l.mapHom_onPoints m]
    exact (hl v).map (l.mapHom m f)) (hb.map f)

end Langlands.Stabilization.Geometric

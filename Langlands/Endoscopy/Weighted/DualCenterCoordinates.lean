import Langlands.Endoscopy.LocalDuality.PinnedCentre

/-! # Dual torus coordinates for twisted endoscopic centralizers -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo GroupScheme

/-- Pullback of a complex character along the integral cocharacter map `f`.
For the inclusion of the barred coroot lattice in `D.Y` this is `τ_ad`. -/
def dualProjection {D E : BasedDatum} (f : E.Y →+ D.Y) : DualTorus D →* DualTorus E where
  toFun κ := κ.comp f.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The component of the identity in a subgroup, viewed back in the dual torus. -/
def dualNeutral (D : BasedDatum) (S : Subgroup (DualTorus D)) : Subgroup (DualTorus D) := by
  let eval : S →* (D.Y → ℂˣ) :=
    { toFun := fun t y => t.val (.ofAdd y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  letI : TopologicalSpace S := TopologicalSpace.induced eval inferInstance
  letI : IsTopologicalGroup S := isTopologicalGroup_induced eval
  exact (Subgroup.connectedComponentOfOne S).map S.subtype

variable (D H : BasedDatum.{0,0,0})

/-- A closed embedding of complex dual groups with specified torus coordinates. -/
structure DualPlacement where
  inclusion : complexDual H ⟶ complexDual D
  closed : IsClosedSubgroup inclusion
  characters : D.Y →+ H.Y
  onto : Function.Surjective characters
  torus : ∀ κ : DualTorus H, dualSection H κ ≫ inclusion.hom.hom =
    dualSection D (dualProjection (D := H) (E := D) characters κ)

namespace DualPlacement
/-- The ambient dual group in its own torus coordinates. -/
def ambient : DualPlacement D D where
  inclusion := 𝟙 _
  closed := by
    unfold IsClosedSubgroup
    change IsClosedImmersion (𝟙 (complexDual D).X.left)
    infer_instance
  characters := AddMonoidHom.id _
  onto := Function.surjective_id
  torus κ := by rw [Grp.id_hom_hom, Category.comp_id]; rfl

variable {D H} (i : DualPlacement D H)

/-- Torus points of the subgroup in the ambient coordinates. -/
def onTorus : DualTorus H →* DualTorus D := dualProjection i.characters

/-- Full dual centre of the embedded group. -/
def center : Subgroup (DualTorus D) := (dualCentre H).map i.onTorus

/-- Full Galois-fixed dual centre, using the subgroup's own pinned action. -/
def fixedCenter {Γ : Type*} [Group Γ] (ρ : Γ →* basedAutomorphisms H.datum H.base) :
    Subgroup (DualTorus D) := (LocalDuality.pinnedFixedCentre H ρ).map i.onTorus

/-- `i` identifies its source with the neutral component of the centralizer
of `s θ` inside `m`. The defining equation for the full centralizer is tested
after pullback to every complex scheme. -/
def IsInduced {M : BasedDatum.{0,0,0}} (m : DualPlacement D M)
    (θ : basedAutomorphisms D.datum D.base) (s : DualTorus D) : Prop :=
  ∃ (C : GroupScheme (Spec (CommRingCat.of ℂ))) (j : C ⟶ complexDual M),
    IsClosedSubgroup j ∧
    (∀ (X : Over (Spec (CommRingCat.of ℂ))) (g : X ⟶ (complexDual M).X),
      (∃ x : X ⟶ C.X, x ≫ j.hom.hom = g) ↔
        let y := g ≫ m.inclusion.hom.hom
        let t := toUnit X ≫ dualSection D s
        y * t = t * (y ≫ (dualPinnedAction D θ).asIso.hom.hom.hom)) ∧
    ∃ (_ : Smooth C.X.hom) (_ : IsAffineHom C.X.hom),
      ∃ e : complexDual H ≅ identityComponent C,
        e.hom ≫ identityComponentι C ≫ j ≫ m.inclusion = i.inclusion

end DualPlacement
end Langlands.Endoscopy.Weighted

import Langlands.AbelianScheme.PolarizedFiniteLevel.ArtinianPolarizationCohomologyStatement

/-! # Chosen affine covers of actual dual abelian schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 220000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- A finite affine cover together with its finiteness witness. -/
structure FiniteDeRhamAffineCover (X : Scheme.{u}) where
  cover : Scheme.AffineOpenCover.{u} X
  finite : Finite cover.I₀

/-- An actual dual presentation with a finite affine cover on its abelian scheme. -/
abbrev ArtinianDeRhamDual (P : Prerequisites.{u}) {S : Scheme.{u}} (A : AbelianScheme S) :=
  Σ W : DualWitness A, FiniteDeRhamAffineCover (W.dual P).X.left

namespace ArtinianDeRhamDual

variable {P : Prerequisites.{u}} {S : Scheme.{u}} {A : AbelianScheme S}
  (D : ArtinianDeRhamDual P A)

/-- The dual witness of the selected cover. -/
abbrev witness : DualWitness A := D.1

/-- The abelian scheme of the selected dual presentation. -/
abbrev abelian : AbelianScheme S := D.witness.dual P

/-- The selected cover of the dual abelian scheme. -/
abbrev cover : Scheme.AffineOpenCover.{u} D.abelian.X.left := D.2.cover

instance : Finite D.cover.I₀ := D.2.finite

variable {R : Type u} [CommRing R] {A₁ A₂ : AbelianScheme (Spec (CommRingCat.of R))}
  (D₁ : ArtinianDeRhamDual P A₁) (D₂ : ArtinianDeRhamDual P A₂) (I : Ideal R)

/-- Its degree-one de Rham module. -/
abbrev cohomology := H1 D₁.abelian.X.hom D₁.cover

/-- Its degree-one cohomology after restriction to the quotient. -/
abbrev quotientCohomology := H1 (scalarStructure D₁.abelian.X.hom (R ⧸ I))
  (scalarAffineCover D₁.abelian.X.hom (R ⧸ I) D₁.cover)

/-- The canonical comparison of the quotient of the dual with an actual dual of the quotient. -/
abbrev quotientIso (W : DualWitness (quotientBaseChange I A₁)) :
    quotientBaseChange I D₁.abelian ≅ W.dual P :=
  D₁.witness.baseChangeIso P (quotientBaseMap I) W

/-- A reduced dual endomorphism expressed on the reduction of the given thicker dual. -/
def quotientDualEndomorphism (W : DualWitness (quotientBaseChange I A₁))
    (a : Hom0 (quotientBaseChange I A₁) (quotientBaseChange I A₁)) :
    Hom0 (quotientBaseChange I D₁.abelian) (quotientBaseChange I D₁.abelian) :=
  comp0 _ _ _ (homToHom0 (D₁.quotientIso I W).hom)
    (comp0 _ _ _ (W.dualEndomorphismHom0 P a) (homToHom0 (D₁.quotientIso I W).inv))

/-- The contravariant dual marking, expressed in the direction from the new thicker
scheme's reduced dual to the reference thicker scheme's reduced dual. -/
def quotientDualMarking (W : DualWitness (quotientBaseChange I A₁))
    (e : quotientBaseChange I A₂ ≅ quotientBaseChange I A₁) :
    quotientBaseChange I D₂.abelian ≅ quotientBaseChange I D₁.abelian :=
  let W' := D₂.witness.pullback P (quotientBaseMap I)
  D₂.quotientIso I W' ≪≫ (W'.mapIso P W e).symm ≪≫ (D₁.quotientIso I W).symm

/-- The reduced polarization expressed in the reduction of the thicker dual. -/
abbrev quotientPolarization (W : DualWitness (quotientBaseChange I A₁))
    (lam : quotientBaseChange I A₁ ⟶ W.dual P) :
    quotientBaseChange I A₁ ⟶ quotientBaseChange I D₁.abelian :=
  lam ≫ (D₁.quotientIso I W).inv

/-- The transported polarization is still an isogeny. -/
lemma quotientPolarization_isIsogeny (W : DualWitness (quotientBaseChange I A₁))
    (lam : quotientBaseChange I A₁ ⟶ W.dual P) (h : W.IsPolarization P lam) :
    IsIsogeny (D₁.quotientPolarization I W lam) :=
  h.1.comp (isIsogeny_of_iso (D₁.quotientIso I W).symm)

/-- The comparison at the new marked object is the composition of the oriented
marking with the comparison at the reference object and the contravariant dual map. -/
lemma quotientDualMarking_comp (W : DualWitness (quotientBaseChange I A₁))
    (e : quotientBaseChange I A₂ ≅ quotientBaseChange I A₁) :
    let W' := D₂.witness.pullback P (quotientBaseMap I)
    (D₁.quotientDualMarking D₂ I W e).hom ≫ (D₁.quotientIso I W).hom ≫ W'.map P W e.hom =
      (D₂.quotientIso I W').hom := by
  let W' := D₂.witness.pullback P (quotientBaseMap I)
  let d := W'.mapIso P W e
  let g := D₁.quotientIso I W
  let g' := D₂.quotientIso I W'
  change (g'.hom ≫ d.inv ≫ g.inv) ≫ g.hom ≫ d.hom = g'.hom
  simp

/-- The rational Rosati equation is unchanged after transporting the target of the
polarization and conjugating the dual endomorphism through the same isomorphism. -/
lemma quotientPolarization_dual_relation (W : DualWitness (quotientBaseChange I A₁))
    (lam : quotientBaseChange I A₁ ⟶ W.dual P) (a b : Hom0 (quotientBaseChange I A₁) (quotientBaseChange I A₁))
    (h : comp0 _ _ _ a (homToHom0 lam) = comp0 _ _ _ (homToHom0 lam) (W.dualEndomorphismHom0 P b)) :
    comp0 _ _ _ a (homToHom0 (D₁.quotientPolarization I W lam)) =
      comp0 _ _ _ (homToHom0 (D₁.quotientPolarization I W lam)) (D₁.quotientDualEndomorphism I W b) := by
  let e := D₁.quotientIso I W
  let d := W.dualEndomorphismHom0 P b
  have he : comp0 _ _ _ (homToHom0 e.inv) (D₁.quotientDualEndomorphism I W b) =
      comp0 _ _ _ d (homToHom0 e.inv) := by
    change comp0 _ _ _ (homToHom0 e.inv)
      (comp0 _ _ _ (homToHom0 e.hom) (comp0 _ _ _ d (homToHom0 e.inv))) = _
    rw [← comp0_assoc, comp0_homToHom0, e.inv_hom_id, homToHom0_id, id0_comp0]
  change comp0 _ _ _ a (homToHom0 (lam ≫ e.inv)) =
    comp0 _ _ _ (homToHom0 (lam ≫ e.inv)) (D₁.quotientDualEndomorphism I W b)
  calc
    _ = comp0 _ _ _ (comp0 _ _ _ a (homToHom0 lam)) (homToHom0 e.inv) := by
      rw [comp0_assoc, comp0_homToHom0]
    _ = comp0 _ _ _ (homToHom0 lam) (comp0 _ _ _ d (homToHom0 e.inv)) := by rw [h, comp0_assoc]
    _ = _ := by rw [← he, ← comp0_assoc, comp0_homToHom0]

end ArtinianDeRhamDual

end Langlands.AbelianScheme.PolarizedFiniteLevel

import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient
import Langlands.AlgebraicGeometry.KernelFlatBaseChange

/-! # Invariant ideals from schematic closure -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.KernelFlatBaseChange

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent

private theorem map_comap_of_flat_pullback {P X Y Z : Scheme.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) [Flat g] [QuasiCompact f] (I : X.IdealSheafData) :
    (I.map f).comap g = (I.comap a).map b := by
  let e := I.comapIso a
  have hI : IsPullback (e.hom ≫ pullback.snd a I.subschemeι)
      (I.comap a).subschemeι I.subschemeι a :=
    (IsPullback.of_hasPullback a I.subschemeι).flip.of_iso' e (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp [e]) (by simp) (by simp)
  simpa only [Scheme.IdealSheafData.map] using ker_comap_of_flat_of_isPullback (hI.paste_vert h)

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} (D : Datum p G)
  [Flat p] {W : G.X.left.Opens} [QuasiCompact W.ι]

/-- Schematic closure in the group preserves the invariance of an ideal
on an invariant quasi-compact open. -/
theorem Datum.ideal_map_open_invariant
    (hW : D.source ⁻¹ᵁ W = D.target ⁻¹ᵁ W) (I : W.toScheme.IdealSheafData)
    (hI : I.comap (D.source ∣_ W) =
      I.comap ((D.relationScheme.isoOfEq hW).hom ≫ (D.target ∣_ W))) :
    (I.map W.ι).comap D.source = (I.map W.ι).comap D.target := by
  have hF : Flat (fst p) := inferInstanceAs (Flat (pullback.fst p p))
  have hS : Flat (snd p) := inferInstanceAs (Flat (pullback.snd p p))
  have : Flat D.source := MorphismProperty.of_isPullback (P := @Flat) D.source_pullback.flip hF
  have : Flat D.target := MorphismProperty.of_isPullback (P := @Flat) D.target_pullback.flip hS
  rw [map_comap_of_flat_pullback (isPullback_morphismRestrict D.source W),
    map_comap_of_flat_pullback (D.targetRestrictPullback hW), hI]

variable {D} (Q : InvariantOpenQuotient D W)

/-- The ideal of the schematic closure of the pullback of a closed subscheme
of the quotient of the open. -/
def InvariantOpenQuotient.closureIdeal (I : Q.obj.left.IdealSheafData) : G.X.left.IdealSheafData :=
  (I.comap Q.proj).map W.ι

/-- Pullback from the quotient followed by schematic closure gives an invariant ideal. -/
theorem InvariantOpenQuotient.closureIdeal_invariant (I : Q.obj.left.IdealSheafData) :
    (Q.closureIdeal I).comap D.source = (Q.closureIdeal I).comap D.target := by
  let a := D.source ∣_ W
  let b := (D.relationScheme.isoOfEq Q.invariant).hom ≫ (D.target ∣_ W)
  have ha : a ≫ W.ι = (D.source ⁻¹ᵁ W).ι ≫ D.source := morphismRestrict_ι _ _
  have hb : b ≫ W.ι = (D.source ⁻¹ᵁ W).ι ≫ D.target := (D.targetRestrictPullback Q.invariant).w
  have hrel := Q.relation a b (D.source ⁻¹ᵁ W).ι ha.symm hb.symm
  apply D.ideal_map_open_invariant Q.invariant
  change (I.comap Q.proj).comap a = (I.comap Q.proj).comap b
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hrel]

end Langlands.GroupScheme.Descent

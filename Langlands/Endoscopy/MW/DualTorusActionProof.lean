import Langlands.Endoscopy.MW.DualTorusAction

/-! # Realizing the root datum actions on both torus lattices -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality
set_option backward.isDefEq.respectTransparency false

namespace DualTorusAction
variable (D : BasedDatum.{0,0,0})

private theorem character (a : D.datum.Aut) (y : D.Y) :
    (dualTorusAut D a).hom ≫ charOf ℂ y = charOf ℂ (a.coweightEquiv y) :=
  torusAut_inv_comp_charOf ℂ a.coweightEquiv.toAddEquiv.symm y

private theorem cocharacter (a : D.datum.Aut) (x : D.X) :
    cocharEquiv ℂ D.datum.flip x ≫ (dualTorusAut D a).hom =
      cocharEquiv ℂ D.datum.flip (a.weightEquiv x) := by
  obtain ⟨z, hz⟩ := (cocharEquiv ℂ D.datum.flip).surjective
    (cocharEquiv ℂ D.datum.flip x ≫ (dualTorusAut D a).hom)
  rw [← hz]
  apply congrArg (cocharEquiv ℂ D.datum.flip)
  apply D.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change D.datum.toLinearMap z y = D.datum.toLinearMap (a.weightEquiv x) y
  have ht : D.datum.toLinearMap (a.weightEquiv x) y = D.datum.toLinearMap x (a.coweightEquiv y) :=
    LinearMap.congr_fun (a.toHom.weight_coweight_transpose_apply _ _ y) x
  rw [ht]
  change D.datum.flip.toLinearMap y z = D.datum.flip.toLinearMap (a.coweightEquiv y) x
  rw [← latticePairing_charOf_cocharEquiv ℂ, ← latticePairing_charOf_cocharEquiv ℂ, hz,
    latticePairing_apply, latticePairing_apply, Category.assoc, character]

private theorem square (a : basedAutomorphisms D.datum D.base) :
    dualTorusInclusion D ≫ (dualPinnedAction D a).asIso.hom =
      CommGroupScheme.groupHom (dualTorusAut D a.val).hom ≫ dualTorusInclusion D := by
  let b := flipBased D.datum D.base a
  have h := splitOuterAction_square (dualDatum D) ℂ b
  have hb : b.val.weightEquiv = a.val.coweightEquiv.symm := by
    ext y
    exact flipAut_weight D.datum a.val y
  rw [hb, LinearEquiv.symm_symm] at h
  exact h

private theorem inverse {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (u : p.basedRootDatumAut) :
    (∀ χ : characterLattice p.torus, (u⁻¹).val.weightEquiv χ =
      (p.isoOfBasedRootDatumAut u).torusIso.hom ≫ χ) ∧
    ∀ y : cocharacterLattice p.torus, (u⁻¹).val.coweightEquiv y =
      y ≫ (p.isoOfBasedRootDatumAut u).torusIso.hom := by
  constructor
  · intro χ
    have h := p.basedRootDatumAutTorusLift_character u⁻¹
    rw [map_inv] at h
    exact (DFunLike.congr_fun h χ).symm
  · intro y
    exact (DFunLike.congr_fun (p.basedRootDatumAutTorusLift_cocharacter u) y).symm

end DualTorusAction

/-- Duality of the torus actions, with the inverse convention for the twist. -/
theorem dualTorusAction : DualTorusActionStatement := by
  refine ⟨fun D a => ⟨DualTorusAction.character D a, DualTorusAction.cocharacter D a,
    fun t => dualTorusSections_precomp D a.coweightMap.toAddMonoidHom t⟩,
    DualTorusAction.square, ?_⟩
  intro F _ G _ d θ
  obtain ⟨hw, hc⟩ := DualTorusAction.inverse d.toSplitPinning (pinnedTwist d θ)
  refine ⟨hw, fun t => ?_⟩
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => t (Multiplicative.ofAdd x)) (hc y.toAdd)

end Langlands.Endoscopy.MW

import Langlands.Endoscopy.MW.TorusPinning
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.MatrixConjugation
import Langlands.GroupScheme.Reductive.PinnedWeylInner

/-! # Inner correction from agreement on a maximal torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo Parameter

private theorem inner_of_torus_fixed {G : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (E : CategoryTheory.Aut G)
    (h : p.inclusion ≫ E.asIso.hom = p.inclusion) :
    ∃ y : rationalPoints G, Aut.of (G.innerIso y) = E := by
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence ℂ G p.isConnectedReductive
  have hs : characterAut (Iso.refl p.torus) = 1 := by
    apply LinearEquiv.ext
    intro χ
    exact Category.id_comp χ
  obtain ⟨x, hx⟩ := p.exists_adjointPoint_of_weylImage hq E.asIso (Iso.refl p.torus)
    (h.trans (Category.id_comp p.inclusion).symm) (by rw [hs]; exact Subgroup.one_mem _)
  obtain ⟨y, rfl⟩ := hq.exists_basePoint_lift x
  rw [SplitPinning.innerAction_basePointIso_lift hq y] at hx
  exact ⟨y, Aut.ext hx⟩

private theorem dual_torus_fixed (D : BasedDatum.{0,0,0})
    (E : CategoryTheory.Aut (complexDual D))
    (h : ∀ t, dualSection D t ≫ E.asIso.hom.hom.hom = dualSection D t) :
    (complexPin D).inclusion ≫ E.asIso.hom = (complexPin D).inclusion := by
  let T := (complexPin D).torus.toGrp
  have : Smooth T.X.hom := (complexPin D).isSplitTorus.smooth
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ T.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨t, rfl⟩ := (dualTorusSections D).surjective x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact h t

/-- Conjugation on the dual torus determines the pinned lift up to inner correction. -/
theorem torusPinning : TorusPinningStatement := by
  intro D n R hR g hg a ha
  obtain ⟨f, hf⟩ := exists_lift_conj R hR (complexPin D).isConnectedReductive g hg
  let b := dualPinnedAction D a
  have ht (t : DualTorus D) : dualSection D t ≫ f.hom.hom.hom =
      dualSection D (dualAction D a.val t) := by
    have : IsClosedImmersion R.hom.hom.left := hR
    have : Mono R.hom.hom := Over.mono_of_mono_left _
    exact R.rationalMatrix_injective ((hf _).trans (ha t))
  have hfix := dual_torus_fixed D (b * (Aut.of f)⁻¹) (by
    intro s
    obtain ⟨t, rfl⟩ := (dualAction D a.val).surjective s
    change dualSection D (dualAction D a.val t) ≫ (f.inv ≫ b.asIso.hom).hom.hom = _
    rw [Grp.comp_hom_hom, ← Category.assoc, ← ht t,
      Category.assoc _ f.hom.hom.hom f.inv.hom.hom, ← Grp.comp_hom_hom,
      f.hom_inv_id, Grp.id_hom_hom, Category.comp_id, ht t]
    exact dualPointAction_section D a t)
  obtain ⟨y, hy⟩ := inner_of_torus_fixed (complexPin D) _ hfix
  refine ⟨y, ?_⟩
  have h := implements_mul R (implements_inner R y) (show Implements R g (Aut.of f) from hf)
  rw [hy, inv_mul_cancel_right] at h
  exact h

end Langlands.Endoscopy.MW

import Langlands.Endoscopy.MW.DualDominant
import Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.GroupScheme.Rational.StandardParabolicClassificationProof
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Dominant representatives via pinned parabolics -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo

namespace DualDominant

local notation "𝕊" => Spec (CommRingCat.of ℂ)

section Pinned
variable {G : GroupScheme 𝕊} [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem exists_dominant [LocallyOfFiniteType G.X.hom] (i : (Gm 𝕊).toGrp ⟶ G) :
    ∃ ν : cocharacterLattice p.torus,
      HomConjugate i (CommGroupScheme.groupHom ν ≫ p.inclusion) ∧
      ∀ j ∈ p.base.support, 0 ≤ p.rootDatum.root' j ν := by
  obtain ⟨eta, hreg, -, hd⟩ := DiagramPinnedNormalizerProof.exists_regular_fixed_dominant p
    (SplitPinning.Iso.refl p)
  obtain ⟨g, ν, hg, hle⟩ := exists_innerIso_comp_eq_dominant_cocharacter
    p.isConnectedReductive (p.isMaximalTorus.isMaximalSplitTorus p.isSplitTorus) hreg i
  refine ⟨ν, ⟨g, hg⟩, fun j hj => ?_⟩
  change 0 ≤ p.rootDatum.toLinearMap (p.rootDatum.root j) ν
  rw [p.isRootDatum.1]
  have hj' : p.rootDatum.root j ∈ roots p.inclusion := by
    rw [← p.isRootDatum.2.1]
    exact Set.mem_range_self j
  exact RelativeRoot.nonnegative_rootSupport_of_parabolic_le p.isSplitTorus p.inclusion eta ν hle
    _ hj' (hd j hj)

private theorem unique_dominant (ν ξ : cocharacterLattice p.torus)
    (h : HomConjugate (CommGroupScheme.groupHom ν ≫ p.inclusion)
      (CommGroupScheme.groupHom ξ ≫ p.inclusion))
    (hd : ∀ j ∈ p.base.support, 0 ≤ p.rootDatum.root' j ν)
    (hd' : ∀ j ∈ p.base.support, 0 ≤ p.rootDatum.root' j ξ) : ν = ξ := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨s, z, hs, hu, hc⟩ := diagramPinnedAlignment p p (G.innerIso g)
  have hi : (Iso.refl G) = s.groupIso := by
    apply hu (SplitPinning.Iso.refl p) g⁻¹
    apply Iso.ext
    change 𝟙 G = (G.innerIso g⁻¹).hom ≫ (G.innerIso g).hom
    rw [innerIso_inv_hom, Iso.inv_hom_id]
  have he := (hc ν ξ hd hd' hg).1
  have eq : CommGroupScheme.groupHom ν ≫ p.inclusion = CommGroupScheme.groupHom ξ ≫ p.inclusion := by
    rw [← hg]
    conv_rhs => rw [← he, Category.assoc, ← Iso.trans_hom, ← hs, ← hi, Iso.refl_hom, Category.comp_id]
  have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  have hw := congrArg (fun f : (Gm 𝕊).toGrp ⟶ G => f.hom.hom) eq
  apply CommGroupScheme.hom_ext_points
  intro U t
  apply (cancel_mono p.inclusion.hom.hom).mp
  rw [Category.assoc, Category.assoc]
  exact congrArg (t ≫ ·) hw

end Pinned

variable (D : BasedDatum.{0,0,0})

private theorem dominant_iff (x : D.X) :
    (∀ j ∈ (complexPin D).base.support,
      0 ≤ (complexPin D).rootDatum.root' j (cocharEquiv ℂ D.datum.flip x)) ↔
    ∀ j ∈ D.simple, 0 ≤ D.datum.coroot' j x := by
  have hs (j : D.I) : j ∈ (complexPin D).base.support ↔ j ∈ D.simple :=
    (basedChevGroup ℂ (dualDatum D).datum (dualDatum D).base).splitPinning_simple_iff j
  have hr (j : D.I) : (complexPin D).rootDatum.root' j (cocharEquiv ℂ D.datum.flip x) =
      D.datum.coroot' j x := by
    have hP : IsRootDatumOf (dualTorusInclusion D) (chevDatum ℂ D.datum.flip) :=
      (complexPin D).isRootDatum
    change (chevDatum ℂ D.datum.flip).toLinearMap ((chevDatum ℂ D.datum.flip).root j)
      (cocharEquiv ℂ D.datum.flip x) = _
    rw [chevDatum_root, hP.1, latticePairing_charOf_cocharEquiv]
    rfl
  exact ⟨fun h j hj => hr j ▸ h j ((hs j).mpr hj), fun h j hj =>
    (hr j).symm ▸ h j ((hs j).mp hj)⟩

theorem action (a : basedAutomorphisms D.datum D.base) (x : D.X) :
    dualCocharacter D x ≫ (dualPinnedAction D a).asIso.hom =
      dualCocharacter D (a.val.weightEquiv x) := by
  let b := flipBased D.datum D.base a
  let τ := torusAut ℂ b.val.weightEquiv.toAddEquiv
  have ht : cocharEquiv ℂ D.datum.flip x ≫ τ.inv =
      cocharEquiv ℂ D.datum.flip (a.val.weightEquiv x) := by
    obtain ⟨z, hz⟩ := (cocharEquiv ℂ D.datum.flip).surjective (cocharEquiv ℂ D.datum.flip x ≫ τ.inv)
    rw [← hz]
    apply congrArg (cocharEquiv ℂ D.datum.flip)
    apply D.datum.toPerfPair.injective
    apply LinearMap.ext
    intro y
    change D.datum.flip.toLinearMap y z = _
    rw [← latticePairing_charOf_cocharEquiv ℂ D.datum.flip, hz, ← latticePairing_comp_left,
      torusAut_inv_comp_charOf, latticePairing_charOf_cocharEquiv]
    have e : b.val.weightEquiv.symm y = a.val.coweightEquiv y := by
      apply b.val.weightEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      change y = (flipAut D.datum a.val).weightEquiv _
      rw [flipAut_weight, LinearEquiv.symm_apply_apply]
    change D.datum.toLinearMap x (b.val.weightEquiv.symm y) = _
    rw [e]
    exact (a.val.toLinearMap_weightEquiv x y).symm
  unfold dualCocharacter
  rw [Category.assoc, show dualTorusInclusion D ≫ (dualPinnedAction D a).asIso.hom =
    CommGroupScheme.groupHom τ.inv ≫ dualTorusInclusion D from
      splitOuterAction_square (dualDatum D) ℂ b, ← Category.assoc]
  change CommGroupScheme.groupHom (cocharEquiv ℂ D.datum.flip x ≫ τ.inv) ≫ dualTorusInclusion D = _
  rw [ht]

end DualDominant

open DualDominant

/-- Conjugacy and the pinned stabilizer of a dual cocharacter. -/
theorem dualDominant : DualDominantStatement := by
  intro D i
  have := (complexPin D).isConnectedReductive.smooth
  obtain ⟨ν, h, hd⟩ := exists_dominant (complexPin D) i
  obtain ⟨x, rfl⟩ := (cocharEquiv ℂ D.datum.flip).surjective ν
  have hx := (dominant_iff D x).mp hd
  have hu (y : D.X) (hy : HomConjugate i (dualCocharacter D y))
      (hdy : ∀ j ∈ D.simple, 0 ≤ D.datum.coroot' j y) : y = x :=
    (cocharEquiv ℂ D.datum.flip).injective (unique_dominant (complexPin D) _ _
      (hy.symm.trans h) ((dominant_iff D y).mpr hdy) hd)
  refine ⟨x, h, hx, hu, ?_⟩
  intro a
  change HomConjugate i (dualCocharacter D x) at h
  have h' := h.postcomp (dualPinnedAction D a).asIso.hom
  rw [action] at h'
  constructor
  · intro ha
    apply hu _ (ha.trans h')
    intro j hj
    obtain ⟨k, rfl⟩ := a.val.indexEquiv.surjective j
    rw [a.val.coroot'_weightEquiv]
    exact hx k ((a.property k).mpr hj)
  · intro ha
    rw [ha] at h'
    exact h.trans h'.symm

end Langlands.Endoscopy.MW

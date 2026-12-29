import Langlands.Endoscopy.LieTrace.OrdinaryToralImage
import Langlands.Endoscopy.LieTrace.OrdinaryJointQuotient

/-! # Ordinary image fibres at a common regular parameter -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality LieKernel Weighted Weighted.RationalLie Nonstandard
open Nonstandard.PrescribedDiagrams.Realization Langlands.LocalGalois.Separable
open Weighted.StableToralClassProof OrdinaryContext
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {D : OrdinaryData G H} {y : Space H} {x : Space G}

/-- The two toral classes computed from a single diagonalization of a row.
The ambient class describes the image relation on the whole stable row. -/
def OrdinaryContext.IsRowFibre (C : OrdinaryContext K G G H) (D : OrdinaryData G H)
    (y : Space H) (Y : ToralPoint (pinningDatum C.pinH) K) : Prop :=
  y ∈ stableToralClass C.pinH Y ∧
  ∀ z ∈ stable H K y, ∀ x, D.image z x ↔ x ∈ stableToralClass C.pinS (C.ambientCoordinates Y)

theorem OrdinaryContext.IsRowFibre.at_bases {Y : ToralPoint (pinningDatum C.pinH) K}
    (h : C.IsRowFibre D y Y) {b : Space H} {a : Space G}
    (hb : b ∈ stableToralClass C.pinH Y)
    (ha : a ∈ stableToralClass C.pinS (C.ambientCoordinates Y)) :
    y ∈ stable H K b ∧ (∀ z ∈ stable H K y, ∀ x, D.image z x ↔ x ∈ stable G K a) :=
  ⟨(mem_iff_conjugate C.pinH Y hb y).mp h.1, fun z hz x =>
    (h.2 z hz x).trans (mem_iff_conjugate C.pinS _ ha x)⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [IsAlgClosure F K]

theorem OrdinaryGeometry.image_iff_mem_toralTargets (h : OrdinaryGeometry C D)
    (ht : ∀ g, C.twist g = g) (hp : C.HasPinnedDualGroups) (hy : y ∈ C.Rows) :
    D.image y x ↔ x ∈ C.toralTargets y := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  rw [h.image_iff ht]
  exact ⟨fun ⟨a⟩ => a.mem_toralTargets hp.carriesRoots hy,
    nonempty_imageAt_of_mem_toralTargets hp⟩

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}

/-- Each row admits a common parameter whose toral coordinates describe
both sides of the ordinary correspondence. -/
theorem OrdinaryContext.RealizesPointed.row_fibre (hd : RealizesPointed (C := C) d π φ)
    (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hp : C.HasPinnedDualGroups)
    (hy : y ∈ D.rows) :
    ∃ (Y : ToralPoint (pinningDatum C.pinH) K)
      (c : RegularParameter π d.parameterAction d.rootSet),
      ToralRegular Y ∧ ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val ∧
      C.IsRowFibre D y Y := by
  rw [h.1] at hy
  obtain ⟨Y, c, hr, hs, hc, hY, hZ⟩ := hd.row hp.carriesRoots hy
  refine ⟨Y, c, hr, hs, hc, ?_, fun z hz x => ?_⟩
  · rw [← hY]
    exact ⟨1, by rw [map_one, Module.End.one_apply]⟩
  · rw [h.image_iff_mem_toralTargets ht hp (row_stable hy hz), hZ z hz]

end Langlands.Endoscopy.LieTrace

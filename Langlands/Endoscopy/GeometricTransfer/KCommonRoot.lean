import Langlands.Endoscopy.GeometricTransfer.KRegularRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviNormDet
import Langlands.Endoscopy.MW.KPinnedProof
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # The common moving determinant on a real K-space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 90000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer MW
open scoped SimultaneousTransfer.PointInstances

namespace PinnedDet
variable {k : Type} [Field k] {G H J D : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom J.X.hom] [IsAffineHom D.X.hom]
  {α : G ≅ G} {β : H ≅ H} {θ : J ≅ J} {σ : D ≅ D}

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem inner (f : G ≅ H) (x : rationalPoints H) :
    IsFppfInnerEquivalent (f ≪≫ H.innerIso x) f := by
  simpa only [IsFppfInnerEquivalent, Iso.trans_assoc, Iso.symm_symm_eq] using
    (isFppfLocallyInner_innerIso _ x).transport f.symm

/-- The based transport of the twist is read on the pinned torus of any norm chart. -/
theorem weight (A : NormChart α θ) (χ : characterLattice A.P.torus) :
    (basedTransport A.P A.P α).weightMap χ = A.a.torusIso.inv ≫ χ := by
  let P := A.P
  let a := A.a
  have hi : P.inclusion ≫ a.groupIso.inv =
      CommGroupScheme.groupHom a.torusIso.inv ≫ P.inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc, a.square, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (a.torusIso.inv ≫ a.torusIso.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  let w : P.rootDatum.Aut := rootDatumEquivOfTorusCompatibleIso
    P.isConnectedReductive P.isConnectedReductive P.isSplitTorus P.isSplitTorus
    P.isMaximalTorus P.isMaximalTorus a.groupIso.symm a.torusIso.symm hi P.isRootDatum P.isRootDatum
  have hw (c : characterLattice P.torus) : w.weightMap c = a.torusIso.inv ≫ c :=
    rootDatumEquivOfTorusCompatibleIso_weightMap P.isConnectedReductive P.isConnectedReductive
      P.isSplitTorus P.isSplitTorus P.isMaximalTorus P.isMaximalTorus a.groupIso.symm
      a.torusIso.symm hi P.isRootDatum P.isRootDatum c
  have ha : IsFppfInnerEquivalent a.groupIso α := by rw [show a.groupIso = _ from A.pinned]; exact inner α A.e
  have h : InducesBased P P α w := by
    refine ⟨a.groupIso, a.torusIso, ha, a.square, hw, ?_⟩
    intro i
    have he : w.indexEquiv i = a.indexEquiv i := by
      apply P.rootDatum.root.injective
      rw [← w.root_weightMap_apply P.rootDatum P.rootDatum, hw]
      exact a.root_eq i
    rw [he]
    exact a.simple_iff i
  change (basedTransport P P α).weightMap χ = _
  rw [← inducesBased_iff.mp h]
  exact hw χ

/-- Inner discrepancies of the ambient twists disappear upon passing to the pinned tori. -/
theorem intertwine (A : NormChart α θ) (B : NormChart β σ) (E : G ≅ H)
    (x : rationalPoints H) (h : α ≪≫ E = E ≪≫ β ≪≫ H.innerIso x) :
    ∃ t : A.P.torus ≅ B.P.torus, A.a.torusIso ≪≫ t = t ≪≫ B.a.torusIso := by
  have ht : IsFppfInnerEquivalent (α ≪≫ E) (E ≪≫ β) := by
    rw [h]; exact (inner β x).precomp E
  have he := (basedTransport_comp A.P A.P B.P α E).symm.trans
    ((basedTransport_inner A.P B.P ht).trans (basedTransport_comp A.P B.P B.P E β))
  obtain ⟨_, t, _, _, hw, _⟩ := basedTransport_induces A.P B.P E
  refine ⟨t, ?_⟩
  apply Iso.ext_inv
  apply A.P.isSplitTorus.hom_ext_of_characters
  intro χ
  have hw' := congrArg (fun f : RootPairing.Equiv A.P.rootDatum B.P.rootDatum => f.weightMap χ) he
  change (basedTransport A.P B.P E).weightMap ((basedTransport A.P A.P α).weightMap χ) =
    (basedTransport B.P B.P β).weightMap ((basedTransport A.P B.P E).weightMap χ) at hw'
  rw [hw, weight A, weight B, hw] at hw'
  rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, Category.assoc]
  exact hw'

theorem equal (A : NormChart α θ) (B : NormChart β σ) (E : G ≅ H)
    (x : rationalPoints H) (h : α ≪≫ E = E ≪≫ β ≪≫ H.innerIso x) :
    B.twistDet = A.twistDet := by
  obtain ⟨t, ht⟩ := intertwine A B E x h
  let u := CommGroupScheme.groupIso t
  have hu : CommGroupScheme.groupHom A.a.torusIso.hom ≫ u.hom =
      u.hom ≫ CommGroupScheme.groupHom B.a.torusIso.hom :=
    congrArg (fun f => CommGroupScheme.groupHom (Iso.hom f)) ht
  apply movingDet_equiv _ _ (Lie.targetEquiv u k)
  intro v
  rw [Lie.targetEquiv_apply, Lie.targetEquiv_apply, ← targetMapLinear_comp_apply, hu,
    targetMapLinear_comp_apply]

end PinnedDet

open Langlands.Stabilization.Geometric
attribute [local instance] MW.componentAffine MW.componentFiniteType geometricAffine

/-- Arbitrary norm data on two components, with possibly different targets. -/
theorem k_det {G H : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {θ : G ≅ G} {σ : H ≅ H}
    (K : KSpace) (i j : K.family.Index) (B : NormData (K.θ i) θ) (A : NormData (K.θ j) σ) :
    B.det = A.det := by
  apply (algebraMap ℝ (AlgebraicClosure ℝ)).injective
  rw [B.descends, A.descends]
  exact PinnedDet.equal A.chart B.chart (K.comparison i j) (K.shiftPoint i j)
    (K.comparison_twist i j)

namespace KDiagram
open KOrbital
open scoped Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- The nonzero root computed using one component and one endoscopic index. -/
def commonRoot (i : K.family.Index) (e : Z.E) : ℂˣ :=
  Units.mk0 (KOrbital.Component.determinantRoot (Z.upper e) (C i) (R e i))
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ArchIntegrals.twistDet_pos (R e i).N)).ne')

theorem commonRoot_eq (i : K.family.Index) (e : Z.E) (δ : Z.RegularRow R) (p : Column K) :
    (Z.commonRoot R i e : ℂ) = Z.rowRoot R δ p := by
  change ArchIntegrals.twistRoot (R e i).N = ArchIntegrals.twistRoot (R δ.1 p.1).N
  unfold ArchIntegrals.twistRoot
  rw [k_det K i p.1 (R e i).N (R δ.1 p.1).N]

end KDiagram
end Langlands.Endoscopy.GeometricTransfer

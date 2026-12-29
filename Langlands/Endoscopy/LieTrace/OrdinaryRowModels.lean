import Langlands.Endoscopy.LieTrace.OrdinaryModelBase
import Langlands.Endoscopy.LieTrace.OrdinaryToralFibre
import Langlands.Endoscopy.Weighted.PointedModel
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof

/-! # Full Levi models for the two sides of ordinary endoscopy -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open LocalDuality LieKernel Weighted Weighted.RationalLie Nonstandard
open Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.PointedDatum
open Weighted.FullLevi
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H}
  {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}
  (hd : RealizesPointed (C := C) d π φ) (hp : C.HasPinnedDualGroups)
  {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F H}
  (hM : IsReductive M.group) (hN : IsReductive N.group)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS))
  (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H)

/-- The root equivalence from the pointed subsystem to the endoscopic pinning. -/
def RealizesPointed.endoscopicEquiv (hd : RealizesPointed (C := C) d π φ)
    (hp : C.HasPinnedDualGroups) :
    RootPairing.Equiv d.H.datum (pinningDatum C.pinH).datum :=
  (hd.adjusted.subsystem hp.carriesRoots).rootEquiv hp.carriesRoots

/-- Two integral full Levi models and local Lie families with common character
coordinates. The ambient family uses the original pinning coordinates. -/
structure RowModels (hd : RealizesPointed (C := C) d π φ) (hp : C.HasPinnedDualGroups)
    (hM : IsReductive M.group) (hN : IsReductive N.group)
    (e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS))
    (es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H) where
  ambient : CoordinateModel C.ambientPinned
    (IsConnectedReductive.of_fieldExtension (K := K) C.pinS.isConnectedReductive)
    M hM π (ambientAction ρG) φ (RootPairing.Equiv.id (pinningDatum C.pinS).datum)
  endoscopic : CoordinateModel C.endoscopicPinned
    (IsConnectedReductive.of_fieldExtension (K := K) C.pinH.isConnectedReductive)
    N hN π d.endoscopicAction φ (hd.endoscopicEquiv hp)
  U : LocalLieFamily ambient.levi e
  W : LocalLieFamily endoscopic.levi (es ())
  good : (d.unweightedData (es := es) U W).Good

namespace RowModels

theorem nonempty : Nonempty (RowModels hd hp hM hN e es) := by
  have hG := quasiSplit_of_rationalChamber diagramStandardLevi C.ambientPinned C.ambientChamber
  have hH := quasiSplit_of_rationalChamber diagramStandardLevi C.endoscopicPinned C.endoscopicChamber
  obtain ⟨R⟩ := CoordinateModel.nonempty (A := C.ambientPinned) (hG := hG.isConnectedReductive)
    (B := M) (hB := hM) (π := π) (ρ := ambientAction ρG) (φ := φ)
    (L := RootPairing.Equiv.id (pinningDatum C.pinS).datum) hG C.ambientChamber (by
      intro τ χ
      change (C.pinS.galoisAction ((φ.symm.trans τ).trans φ)).weightEquiv χ =
        (ambientAction ρG (π.proj τ)).weightEquiv χ
      rw [hd.ambient τ]
      rfl)
  obtain ⟨S⟩ := CoordinateModel.nonempty (A := C.endoscopicPinned) (hG := hH.isConnectedReductive)
    (B := N) (hB := hN) (π := π) (ρ := d.endoscopicAction) (φ := φ)
    (L := hd.endoscopicEquiv hp) hH C.endoscopicChamber hd.weight
  obtain ⟨U, W, h⟩ := d.exists_prescribed_data π e es R.levi S.levi hG R.integral hH S.integral
  exact ⟨⟨R, S, U, W, h⟩⟩

variable {hd hp hM hN e es} (R : RowModels hd hp hM hN e es)

abbrev data := d.unweightedData (es := es) R.U R.W

omit [IsAlgClosure F K] in
/-- At a common parameter the actual endoscopic base point belongs to the
row's toral class, and the ambient base point belongs to the image class. -/
theorem bases {Y : ToralPoint (pinningDatum C.pinH) K}
    {c : RegularParameter π d.parameterAction d.rootSet}
    (hc : toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val) :
    R.W.ambientBase (d.restriction.map c) ∈ stableToralClass C.pinH Y ∧
    R.U.ambientBase (d.ambientImage c) ∈ stableToralClass C.pinS (C.ambientCoordinates Y) := by
  refine ⟨R.endoscopic.ambientBase_mem R.W _ Y ?_,
    R.ambient.ambientBase_mem R.U _ (C.ambientCoordinates Y) ?_⟩
  · exact d.restriction.map_rep hc
  · exact d.ambientImage_projects c _ hc

variable {D : OrdinaryData G H} {y : Space H}

/-- One pair of families describes all stable rows and the full image fibres. -/
theorem row (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g) (hy : y ∈ D.rows) :
    ∃ (Y : ToralPoint (pinningDatum C.pinH) K)
      (c : RegularParameter π d.parameterAction d.rootSet),
      ToralRegular Y ∧ ToralRegular (C.ambientCoordinates Y) ∧
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val ∧
      C.IsRowFibre D y Y ∧
      y ∈ stable H K (R.W.ambientBase (d.restriction.map c)) ∧
      ∀ z ∈ stable H K y, ∀ x, D.image z x ↔ x ∈ stable G K (R.U.ambientBase (d.ambientImage c)) := by
  obtain ⟨Y, c, hY, ha, hc, hf⟩ := hd.row_fibre h ht hp hy
  obtain ⟨hb, hx⟩ := R.bases hc
  exact ⟨Y, c, hY, ha, hc, hf, hf.at_bases hb hx⟩

theorem classParameters_of_character (h : OrdinaryGeometry C D) (ht : ∀ g, C.twist g = g)
    (hw : ∀ y ∈ D.rows, ∀ (Y : ToralPoint (pinningDatum C.pinH) K)
      (c : RegularParameter π d.parameterAction d.rootSet),
      ToralRegular Y → ToralRegular (C.ambientCoordinates Y) →
      toralOrbit d.rootSet (pointTransport φ (C.ambientCoordinates Y)) = c.val →
      C.IsRowFibre D y Y →
      ∀ i x, D.image y x → R.U.ambientPoint (d.ambientImage c) i ∈ orbit (rationalPoints G) x →
        R.data.character c i = D.Δ y x) :
    OrdinaryClassParameters R.data K D := by
  intro y hy
  obtain ⟨Y, c, hY, ha, hc, hf, hs, hi⟩ := R.row h ht hy
  exact ⟨c, hs, hi, hw y hy Y c hY ha hc hf⟩

end RowModels
end Langlands.Endoscopy.LieTrace.OrdinaryContext

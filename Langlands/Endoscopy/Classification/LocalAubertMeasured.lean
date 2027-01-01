import Langlands.Endoscopy.Classification.AubertVirtualIndex
import Langlands.Endoscopy.Classification.OrderedRealizationProof
import Langlands.Endoscopy.Classification.OrderedGeometry
import Langlands.Endoscopy.Classification.LocalPrincipalRealizedProof
import Langlands.Endoscopy.Classification.AubertAtKey
import Langlands.Endoscopy.Classification.LocalAubertDiagram
import Langlands.Endoscopy.Classification.LocalReferenceMeasured

/-! # The two co-tempered identities on one measured atlas -/

set_option autoImplicit false
noncomputable section
namespace Langlands.Endoscopy.Classification
open PacketTable PacketTable.AubertFamily CoTempered SimultaneousTransfer
open PrincipalCuts TwistedAubert PacketTable.Transfers
open scoped PointInstances CategoryTheory.MonObj PadicField.CanonicalLocalField
open Langlands.LocalFactor CommonClosure
universe u v w i g r o a d l t z j k m b

set_option maxHeartbeats 2500000

private theorem ordinaryTwistAtKey
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : StarPlace.{t,u} W}
    (x : Key K) (S : StarFieldModels P B)
    (oc : ∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog)
    (quad : K ≠ none → B.CommonTwist S.rep) : B.CommonTwist S.rep := by
  by_cases h : K = none
  · subst K
    obtain ⟨C⟩ := oc rfl
    exact C.field_twists S x
  · exact quad h

namespace PacketTable.Orbital.Atlas.MeasuredRows
open Langlands.GroupScheme HarmonicAnalysis LocalGroup.OrderedOrbits _root_.CategoryTheory
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : Packet.A (B.P x).I} {V : Atlas F D}
    {Y : V.table.row.OrderedCuts x s} (M : V.MeasuredRows Y)

/-- Additional normalizations and symmetries of the ordered row. These do not
include a second list of orbits, a reference grid or the product-test property. -/
structure ReferenceNormalization (cv : V.Covers (D.choice x s)) where
  scale : ∀ δ, (M.classes.scale δ : ℂ) =
    sqrtDiscriminant (Iso.refl M.entry.m.H) (M.entry.m.E.project δ.val.val)
  T : TransferCoordinate.{g,g,j}
  P : TransferCoordinate.{g,g,j}
  N : TransferCoordinate.{g,g,j}
  coord : M.entry.m.AtCoordinate T
  pos : V.FactorEntry (D.choice x s).pos Y.groupOrbits.pos P
  neg : V.FactorEntry (D.choice x s).neg Y.groupOrbits.neg N
  motions : (M.reference cv scale coord pos neg).Motions

/-- Derive the ordered input on the actual measured row. The mixed grid and
reference tests are read from the same classes and quotient measures. -/
theorem orderedInputs (ep : B.TrivialEndpoint) {cv : V.Covers (D.choice x s)}
    (I : M.ReferenceNormalization.{u,v,w,i,g,r,o,a,j} cv)
    (levis : ∀ p t, LeviRows.{g,g,z} F (Y.leviOrbits p t))
    (hr : Y.Restriction F) (hc : ∀ p, Y.ClassDescent p F)
    (hp : ∀ y, B.Presents y)
    (oc : ∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog)
    (hk : V.table.row.InnerKinds x s) (e : Y.rows.Relabel (V.table.row.packetRows x s))
    (R : B.Models) (ambient : R.Induction x s Y.ambient)
    (pos : R.Induction (V.table.row.choice x s).pos.key 0 Y.pos)
    (neg : R.Induction (V.table.row.choice x s).neg.key 0 Y.neg) : Y.Inputs R := by
  obtain ⟨⟨_,_,_,C,mixed⟩,A,hA⟩ :=
    M.charts_and_products ep cv I.scale I.coord I.pos I.neg I.motions
  have grid := (orderedRegular Y C mixed).2 A (A.generated_of_productTests hA)
  have tests := Y.testGeometry_of_weights PrincipalCuts.Descent.strictOrbit Transfer.matching
    C (Y.leviCharts_of_measured levis) (orderedRestriction Bifactor.leviBifactor Y F hr) grid
    (fun p => orderedPartition Bifactor.leviBifactor Y p F (hc p))
  exact tests.inputs orderedCriteria orderedPacketSigns hp oc hk e R ambient pos neg

end PacketTable.Orbital.Atlas.MeasuredRows

private local instance {W : Type u} [Group W] [TopologicalSpace W] {P : StarPlace.{g,u} W} :
    CharZero P.F.Carrier := Algebra.charZero_of_charZero (Padic P.p) P.F.Carrier

namespace LocalSystem

set_option maxHeartbeats 5600000 in
/-- Positive degree on a single atlas. Before any tempered character identity,
the comparison already detects the packet sign and both virtual transfers hold.
Only the ambient key and its selected ordered factors need assignment. -/
theorem measured_diagram
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,max (g+1) r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (c : G.CoTempered ψ)
    {P : StarPlace.{g,u} W} {D : (L.table G.extension).Transfers.{u,v,w,i,g,max (g+1) r,o,a}}
    (A : Orbital.Atlas P.F.Carrier D) (ha : L.transfer G.extension = A.table) :
    let B := L.table G.extension
    let x := G.key ψ
    let T := A.table.row
    ∀ (U : B.AubertFamily.{u,v,w,i,g,max (g+1) r,o,l} G.degree)
      (R : B.GeometricOperators.{u,v,w,i,g,r,o,g} P.F.Carrier) (Z : ∀ s, T.OrderedCuts x s)
      (e : ∀ s, (Z s).rows.Relabel (T.packetRows x s))
      (S : StarFieldModels P B) (_ : PacketCoordinates B) (bases : U.Bases)
      (_ : R.SignInput.{u,v,w,i,g,r,o,g,l,g,b,m} bases S)
      (C : ParameterCharts.{u,v,w,i,g,max (g+1) r,o,a,g,d,k} T (U.source x le_rfl c).swap S)
      (weights : MixedAllWeights.Comparison S U.R),
    let X := C.measured (L.presents _ _) weights
    let Y := X.Y
    ∀ cut : ∀ q, reflect q = q → Y.CutLevi q,
    (∀ q ∈ standard G, ((Z 0).ordinaryChart (e 0) q).levi.ReductivePoints P.F.Carrier) →
    C.Rays (L.presents _ _) weights (Z 0) (e 0) cut →
    (∀ h : G.extension = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    (∀ s, T.InnerKinds x s) →
    (∀ s, R.ComponentCuts x s (Z s).ambient ∧
      R.ComponentCuts (T.choice x s).pos.key 0 (Z s).pos ∧
      R.ComponentCuts (T.choice x s).neg.key 0 (Z s).neg) →
    (∃ gl, A.principal ⟨x,(D.gl x).principal⟩ = some gl) →
    ∀ (rows : ∀ s, A.MeasuredRows (Z s)),
    (∀ s, B.C.kind (B.P x).group = .evenO →
      ((rows s).entry.rep ∈ (B.group x).identity ↔ s ∈ (B.P x).family.plus)) →
    (∀ s p t, Orbital.LeviRows.{g,g,z} P.F.Carrier ((Z s).leviOrbits p t)) →
    (∀ s (cv : A.Covers (D.choice x s)),
      (rows s).ReferenceNormalization.{u,v,w,i,g,max (g+1) r,o,a,j} cv) →
    (∀ s, (Z s).Restriction P.F.Carrier) → (∀ s p, (Z s).ClassDescent p P.F.Carrier) →
    (G.extension ≠ none → B.CommonTwist S.rep) → T.CatalogChoices S.rep (U.source x le_rfl c).swap →
    (∀ s, (Z s).OriginalRows (U.source x le_rfl c).swap) →
    (∀ y : Key G.extension, y = x ∨
      (∃ s, y = (T.choice x s).pos.key ∨ y = (T.choice x s).neg.key) →
      ∀ h c, (U.source y h c).Assigned U.J) →
    Y.Detects (U.R.beta (B.P x).blocks) ∧
    A.table.PrincipalAubert x U.J Y.transport.inputTrace Y.cuts ∧
    T.PrincipalAubert x U.J Y.transport.inputTrace Y.cuts ∧
    (∀ s, A.table.EndoscopicAubert x U.J s) ∧ (∀ s, T.EndoscopicAubert x U.J s) ∧
    (U.source x le_rfl c).Prescribed U.J ∧
    ((B.packet (U.source x le_rfl c).swap.original).MultiplicityFree →
      (B.packet x).MultiplicityFree) ∧
    ∀ V : Comparisons W,
    (L.row.claims V).Hypothesis511 G ∨ (L.row.claims V).Hypothesis1104 G →
    (∃ cl : Closed (n := G.degree) T x, U.Principal T x le_rfl c Y.cuts ∧
      U.Endoscopic T x le_rfl c cl ∧ U.PointPrincipal A.table x le_rfl c Y.cuts ∧
      U.PointEndoscopic A.table x le_rfl c cl) ∧
    L.row.Character G ψ ∧ L.PointCharacter G ψ ∧
    ((L.row.claims V).Hypothesis511 G ∨ ((L.row.claims V).Below G ∧ L.row.Early V G) →
      (B.packet x).MultiplicityFree) := by
  intro B x T U R Z e S coord bases signs C weights X Y cut hlevi rays oc hk cuts lookup
    rows component levis refs hr hc quad choices geo assigned
  have he := signs.duality
  obtain ⟨hs,hv⟩ := signs.star_virtual
  have hp : Y.PrincipalGeometry P.F.Carrier (Z 0) (e 0) :=
    C.geometry (L.presents _ _) weights (Z 0) (e 0) cut hlevi rays
  have tw := ordinaryTwistAtKey x S oc quad
  obtain ⟨gl,first⟩ := lookup
  have cv (s) : A.Covers (D.choice x s) :=
    ⟨⟨A,gl,(rows s).entry,first,(rows s).lookup,component s⟩,rfl⟩
  let M := R.operators.models
  have inputs (s) : (Z s).Inputs M :=
    (rows s).orderedInputs R.endpoint (refs s (cv s)) (levis s) (hr s) (hc s)
      (L.presents _) oc (hk s) (e s) M (R.componentInduction _ _ _ (cuts s).1)
      (R.componentInduction _ _ _ (cuts s).2.1) (R.componentInduction _ _ _ (cuts s).2.2)
  have pr := LocalSystem.principalRealized (F := P.F.Carrier) L.row U x le_rfl c (H := fieldData P.F P.E)
  have hat : L.row.transfer G.extension = A.table.row := congrArg Transfers.row ha
  rw [hat] at pr
  have hpr := pr Y M (Z 0) (e 0) he (inputs 0).1 hp
  have hpt : A.table.PrincipalAubert x U.J Y.transport.inputTrace Y.cuts := by
    rw [he] at hpr ⊢
    exact (A.table.principalAubert_row_iff x M _ _).mp hpr
  have ord (s) := (Z s).endoscopicAubert he (inputs s)
  have pointOrd : ∀ s, A.table.EndoscopicAubert x U.J s := by
    rw [he]
    exact fun s => A.table.endoscopicAubert_of_row x s M
      ((Z s).endoscopicAubert rfl (inputs s))
  let source := U.source x le_rfl c
  let y := source.swap
  have ax := assigned x (.inl rfl) le_rfl c
  have sx := hs x le_rfl c
  have vx := hv x le_rfl c
  refine ⟨X.detects, hpt, hpr, pointOrd, ord, source.prescribed_of_assignment U.J ax sx vx,
    source.free_of_assignment U.J ax, ?_⟩
  intro V h
  have old : (L.row.transfer G.extension).ECR1 y.original ∧
      (L.row.transfer G.extension).ECR2 y.original := by
    rcases h with h | h
    · exact (h G le_rfl y.φ y.tempered).1.2
    · exact (h.1 y.φ y.tempered).1.2
  rw [hat] at old
  have hp' := U.principal_of_aubert T x le_rfl c Y.transport.inputTrace Y.cuts hpr
    (Y.principalKeys X.haar X.matching) old.1 (L.presents _ _)
  have data : OrderedData T S M y :=
    OrderedData.of_catalog fieldExchange coord S.models S (field_isInducing S x).continuous
      tw choices (fun s => ⟨Z s,inputs s,geo s⟩)
  have ordered := endoscopic_of_ordered (L := L.row) (x := x) orderedAubert starCatalog
    swapLabels S coord U le_rfl c M he
  rw [hat] at ordered
  obtain ⟨cl,ho⟩ := ordered data old.2
  have pp := (U.pointPrincipal_iff A.table x le_rfl c R.endpoint hv Y.cuts).mpr hp'
  have po := (U.pointEndoscopic_iff A.table x le_rfl c R.endpoint hv cl).mpr ho
  have chr : B.Paired x ∧ T.ECR1 x ∧ T.ECR2 x := by
    apply U.character_at T le_rfl c (L.presents _ x) ax sx vx hp' (Y.normalized U X.detects) ho
    intro s
    have ap := assigned _ (.inr ⟨s,.inl rfl⟩) (cl s).1.1 (cl s).1.2
    have an := assigned _ (.inr ⟨s,.inr rfl⟩) (cl s).2.1 (cl s).2.2
    exact ⟨U.sideIdentity _ _ le_rfl c sx vx ap (hs _ _ _) (hv _ _ _),
      U.sideIdentity _ _ le_rfl c sx vx an (hs _ _ _) (hv _ _ _)⟩
  have row : L.row.Character G ψ := by
    change B.Paired x ∧ (L.row.transfer G.extension).ECR1 x ∧ (L.row.transfer G.extension).ECR2 x
    rw [hat]
    exact chr
  have point : L.PointCharacter G ψ := by
    change B.Paired x ∧ (L.transfer G.extension).PointECR1 x ∧ (L.transfer G.extension).PointECR2 x
    rw [ha]
    have idx := (localIndex R.endpoint).2.2.2 A.table x
    exact ⟨chr.1,idx.1.mpr chr.2.1,idx.2.1.mpr chr.2.2⟩
  refine ⟨⟨cl,hp',ho,pp,po⟩,row,point,fun hh => source.free_of_assignment U.J ax ?_⟩
  rcases hh with hh | ⟨below,early⟩
  · exact (hh G le_rfl y.φ y.tempered).2.1
  · exact (early.tempered G rfl below (early.restricted G rfl below) y.φ y.tempered).2.1

end LocalSystem
end Langlands.Endoscopy.Classification

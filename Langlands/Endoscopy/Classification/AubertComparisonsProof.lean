import Langlands.Endoscopy.Classification.AubertComparisons
import Langlands.Endoscopy.Classification.AubertRayScale
import Langlands.Endoscopy.Classification.LocalAubertRangeProof
import Langlands.Endoscopy.Classification.LocalAubertProof
import Langlands.Endoscopy.Classification.LocalPrincipalIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalCosetsProof
import Langlands.Endoscopy.Classification.LocalPrincipalFactorLineProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormFamilyProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormIncidenceProof
import Langlands.Endoscopy.Classification.LocalPrincipalNormRowsProof
import Langlands.Endoscopy.SimultaneousTransfer.InductionKernel
import Langlands.Endoscopy.SimultaneousTransfer.OrdinaryInductionTraceProof
import Langlands.Endoscopy.Classification.OrderedAubertProof
import Langlands.Endoscopy.Classification.OrderedGeometry
import Langlands.Endoscopy.Classification.OrderedRestrictionProof
import Langlands.Endoscopy.Classification.OrderedPartitionProof
import Langlands.Endoscopy.Transfer.MatchingProof
import Langlands.Endoscopy.CoTempered.FieldExchangeProof
import Langlands.Endoscopy.SimultaneousTransfer.LeviBifactorProof
import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInductionProof
import Langlands.Endoscopy.Classification.LocalPrincipalReductionProof
import Langlands.Endoscopy.Classification.LocalPrincipalLiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalJacquetProof
import Langlands.Endoscopy.Classification.LocalPrincipalDescentProof
import Langlands.Endoscopy.Classification.LocalPrincipalTraceProof
import Langlands.Endoscopy.Classification.LocalPrincipalInductionProof
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.CoTempered.SwapLabelsProof
import Langlands.Endoscopy.Classification.OrderedPacketSignsProof
import Langlands.Endoscopy.Classification.SwapPrincipal
import Langlands.Endoscopy.Classification.OrderedRegularProof
import Langlands.Endoscopy.Classification.AubertAtlas
import Langlands.Endoscopy.Classification.AubertMeasuredRows
import Langlands.Endoscopy.Classification.AubertMeasuredLevis

/-! # Principal and ordered transfer on a common packet -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open PacketTable PacketTable.AubertFamily CoTempered SimultaneousTransfer
open PrincipalCuts TwistedAubert Aubert.General SimultaneousTransfer.ParabolicChart
universe u v w i g r o a b d l t z j k m

namespace PacketTable.GLComparison

/-- Descent on the base field, including incidence for the translated cosets. -/
theorem baseSteps {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {y : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D y H)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : BaseSteps.{u,v,w,i,g,r,o,a,b,d,l} Y F where
  incidence := fun A => principalIncidenceOver F A
  lifts := fun h hS => h.lifts Bifactor.leviBifactor hS
  charts := fun A => A.traceCharts
  cosets := principalCosets
  deep := deepLifts
  jacquet := principalJacquet
  descent := principalDescent
  trace := principalTrace_of_inductionTrace
    (ordinaryInductionTrace_of_inductionTrace inductionTrace) inductionTrace
  induction := principalInduction
  reduction := LocalSystem.principalReduction

end PacketTable.GLComparison

theorem aubertComparisons : AubertComparisonsStatement.{u,v,w,i,g,r,o,a,b,d,l,t,z,j,k,m} := by
  intro F _ _ _ _ _ W _ _ L K n x h c p _ E H P B D U Y M Z e S coord he oc hk hm
    hgeo charts levi refs hr hc tw choices geo h1 h2
  have od : OrderedData D S M (U.source x h c).swap := by
    refine OrderedData.of_catalog fieldExchange coord S.models S
      (field_isInducing S x).continuous tw choices ?_
    intro s
    obtain ⟨X,V,q,C,mixed⟩ := charts s
    obtain ⟨R,hR⟩ := refs s
    have grid := (Transfers.orderedRegular (Z s) C mixed).2 R (R.generated_of_productTests hR)
    have measured := Transfers.orderedRestriction Bifactor.leviBifactor (Z s) F (hr s)
    have tests := (Z s).testGeometry_of_weights PrincipalCuts.Descent.strictOrbit Transfer.matching
      C (levi s) measured grid
      (fun p => Transfers.orderedPartition Bifactor.leviBifactor (Z s) p F (hc s p))
    have disc := D.innerDiscriminants x s (L.presents K) oc (hk s)
    exact ⟨Z s, ⟨(hm s).1, (hm s).2.1, (hm s).2.2,
      (orderedPacketSigns D x s disc).2 (Z s) (e s), tests.transfer Transfers.orderedCriteria⟩,
      geo s⟩
  obtain ⟨cl,hend⟩ := endoscopic_of_ordered (L := L) orderedAubert starCatalog swapLabels
    S coord U h c M he od h2
  exact ⟨cl, L.principal_of_geometry normRows normIncidence factorLine normFamily U x h c Y
    (Y.baseSteps F) M he (Z 0) (e 0) (hm 0).1 hgeo h1, hend⟩

/-- Consume the two identities in row normalization and also express them
with the index of the subgroup of points on the original matching tests. -/
theorem LocalSystem.aubert_of_charts
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) (c : G.CoTempered ψ)
    (ht : L.row.TemperedInput G) {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {P : StarPlace.{t,u} W} :
    let B := L.row.table G.extension
    let D := L.row.transfer G.extension
    let x := G.key ψ
    ∀ (U : B.AubertFamily.{u,v,w,i,g,r,o,l} G.degree)
      (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D (U.source x le_rfl c).swap H)
      (M : B.Models) (Z : ∀ s, D.OrderedCuts x s)
      (e : ∀ s, (Z s).rows.Relabel (D.packetRows x s))
      (S : StarFieldModels P B) (_ : PacketCoordinates B),
    U.J = B.duality M →
    (∀ h : G.extension = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    (∀ s, D.InnerKinds x s) →
    (∀ s, M.Induction x s (Z s).ambient ∧
      M.Induction (D.choice x s).pos.key 0 (Z s).pos ∧
      M.Induction (D.choice x s).neg.key 0 (Z s).neg) →
    Y.PrincipalGeometry F (Z 0) (e 0) →
    (∀ s, ∃ (X : SourceSpace F) (V : StableSpace F) (q : LocalMatching X V)
      (C : (Z s).GroupChart q), ∀ i j, ∃ (p : Regular V.φ) (a : ℂ), ∀ t,
        (Z s).grid (Transfers.OrderedCuts.pair t) i j = a * V.tests.orbital p (C.target t)) →
    (∀ s, (Z s).LeviCharts.{u,v,w,i,g,r,o,a,b,z} F) →
    (∀ s, ∃ R : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,j,k,m} D x s, R.ProductTests) →
    (∀ s, (Z s).Restriction F) → (∀ s p, (Z s).ClassDescent p F) →
    B.CommonTwist S.rep → D.CatalogChoices S.rep (U.source x le_rfl c).swap →
    (∀ s, (Z s).OriginalRows (U.source x le_rfl c).swap) →
    B.TrivialEndpoint → Y.Detects (U.R.beta (B.P x).blocks) → U.Assigned → U.Star → U.Virtual →
    (U.source x le_rfl c).Prescribed U.J ∧ L.row.Character G ψ ∧ L.PointCharacter G ψ ∧
    (B.packet x).MultiplicityFree ∧ U.PointPrincipal (L.transfer G.extension) x le_rfl c Y.cuts ∧
    ∃ cl : Closed (n := G.degree) (L.transfer G.extension) x,
      U.PointEndoscopic (L.transfer G.extension) x le_rfl c cl := by
  intro B D x U Y M Z e S coord he oc hk hm hgeo charts levi refs hr hc tw choices geo
    endpoint detect ha hs hv
  let y := (U.source x le_rfl c).swap
  have old := (ht G le_rfl y.φ y.tempered).1.2
  obtain ⟨cl,hp,ho⟩ := aubertComparisons (F := F) L.row G.extension G.degree x le_rfl c
    U Y M Z e S coord he oc hk hm hgeo charts levi refs hr hc tw choices geo old.1 old.2
  obtain ⟨hpair,hchar,hfree⟩ := localAubert L.row G ψ c U Y.cuts cl ht ha hs hv hp
    (Y.normalized U detect) ho
  have eq := (localIndex endpoint).2.2.2 (L.transfer G.extension) x
  exact ⟨hpair, hchar, ⟨hchar.1, eq.1.mpr hchar.2.1, eq.2.1.mpr hchar.2.2⟩, hfree,
    (U.pointPrincipal_iff (L.transfer _) x le_rfl c endpoint hv Y.cuts).mpr hp,
    cl, (U.pointEndoscopic_iff (L.transfer _) x le_rfl c endpoint hv cl).mpr ho⟩

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme PrincipalCuts.Rational
open scoped PointInstances CategoryTheory.MonObj

namespace PacketTable.Orbital.Atlas
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (U : Atlas F D)
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} U.table.row s H)
    (Z : U.table.row.OrderedCuts x 0) (e : Z.rows.Relabel (U.table.row.packetRows x 0))

/-- Point-normalized principal entries for a fixed atlas and the translated
level geometry for the same factors. -/
inductive PrincipalCharts : Prop where
  | ofEntries {G T : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
      [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
      {α : G ≅ G} {L : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable L}
      {N : NormData α (Iso.refl T)}
      (A : Y.SchemeModel α) (m : OrbitalMeasures α A.dg) (same : Y.transport.SameHaar)
      (J : OrbitChart (Rational.group S.dg) (connected (B.group x)) 1 1)
      (factors : Factors N (A.source m) S) (compat : N.CompatibleMeasures (A.source m) S)
      (ord : Rational.Ordinary S) (ht : IsConnectedReductive T)
      (cut : ∀ t, reflect t = t → Y.CutLevi t)
      (hlevi : ∀ q ∈ standard x.G, (Z.ordinaryChart e q).levi.ReductivePoints F)
      (entries :
        letI := Y.ambientHaar.2
        letI := Z.connected_secondCountable e
        let M := MatchingData.ofFactors factors compat (A.source_trivial m) ord
        let C := A.coordinates m same
        ∃ R : M.Whittaker,
          U.principal ⟨x,(D.gl x).principal⟩ = some (R.chart C.target J) ∧
          U.principal ⟨s.original,(D.gl s.original).principal⟩ =
            some (R.chart C.source (GLComparison.sourceConnected J s)) ∧
          (Y.sharedRowsOver F Z e cut (U.table.row.rationalRows x M C.target J)).data.RationalRays
            (D := U.table.row) (Y := Y) M C.target J) :
      PrincipalCharts

variable {U Y Z e}

theorem PrincipalCharts.geometry (h : U.PrincipalCharts Y Z e) : Y.PrincipalGeometry F Z e := by
  cases h with
  | ofEntries A m same J factors compat ord ht cut hlevi entries =>
    let _ := Y.ambientHaar.2
    let _ := Z.connected_secondCountable e
    obtain ⟨R,first,second,rays⟩ := entries
    let M := MatchingData.ofFactors factors compat (A.source_trivial m) ord
    let C := A.coordinates m same
    have hx := (U.uses_chart R J C.target first).row
    have hs := (U.uses_chart R (GLComparison.sourceConnected J s) C.source second).row
    rw [s.packetGroup_eq] at hs
    exact .ofFactors A m same J (M.scaledFactors (B.correctionUnit (B.P x).group))
      compat ord ht cut hlevi ⟨hx,hs,rays.scaled (B.correctionUnit (B.P x).group) rfl⟩

end PacketTable.Orbital.Atlas

/-- Specialize the two comparisons to point matching and return both
normalizations for the same family, cuts and ordered choices. -/
theorem aubertComparisons_onAtlas
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (K : Option (Quadratic W)) (n : ℕ) (x : Key K) (h : x.G.degree ≤ n)
    (c : x.G.CoTempered x.ψ) {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {P : StarPlace.{t,u} W}
    {D : (L.table K).Transfers.{u,v,w,i,g,r,o,a}} (A : Orbital.Atlas F D)
    (ha : L.transfer K = A.table) :
    let B := L.table K
    let T := A.table.row
    ∀ (U : B.AubertFamily.{u,v,w,i,g,r,o,l} n)
      (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} T (U.source x h c).swap H)
      (M : B.Models) (Z : ∀ s, T.OrderedCuts x s)
      (e : ∀ s, (Z s).rows.Relabel (T.packetRows x s))
      (S : StarFieldModels P B) (_ : PacketCoordinates B),
    U.J = B.duality M →
    (∀ h : K = none, Nonempty (h ▸ B : PacketTable (W := W) none).OrdinaryCatalog) →
    (∀ s, T.InnerKinds x s) →
    (∀ s, M.Induction x s (Z s).ambient ∧
      M.Induction (T.choice x s).pos.key 0 (Z s).pos ∧
      M.Induction (T.choice x s).neg.key 0 (Z s).neg) →
    A.PrincipalCharts Y (Z 0) (e 0) →
    (∀ s, A.MeasuredRows (Z s)) →
    (∀ s p t, Orbital.LeviRows.{g,b,z} F ((Z s).leviOrbits p t)) →
    (∀ s, ∃ R : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,j,k,m} T x s, R.ProductTests) →
    (∀ s, (Z s).Restriction F) → (∀ s p, (Z s).ClassDescent p F) →
    B.CommonTwist S.rep → T.CatalogChoices S.rep (U.source x h c).swap →
    (∀ s, (Z s).OriginalRows (U.source x h c).swap) →
    B.TrivialEndpoint → U.Virtual →
    A.table.PointECR1 (U.source x h c).swap.original →
    A.table.PointECR2 (U.source x h c).swap.original →
    ∃ cl : Closed (n := n) T x, U.Principal T x h c Y.cuts ∧ U.Endoscopic T x h c cl ∧
      U.PointPrincipal A.table x h c Y.cuts ∧ U.PointEndoscopic A.table x h c cl := by
  intro B T U Y M Z e S coord he oc hk hm hp rows levis refs hr hc tw choices geo ep hv h1 h2
  have use := aubertComparisons.{u,v,w,i,g,r,o,a,b,d,l,t,z,j,k,m} (F := F) L.row K n x h c (H := H) (P := P)
  have eq : L.row.transfer K = A.table.row := congrArg Transfers.row ha
  rw [eq] at use
  have old := (localIndex ep).2.2.2 A.table (U.source x h c).swap.original
  obtain ⟨cl,hp',ho⟩ := use U Y M Z e S coord he oc hk hm hp.geometry
    (fun s => (rows s).charts) (fun s => (Z s).leviCharts_of_measured (levis s)) refs hr hc tw
    choices geo (old.1.mp h1) (old.2.1.mp h2)
  exact ⟨cl,hp',ho,(U.pointPrincipal_iff A.table x h c ep hv Y.cuts).mpr hp',
    (U.pointEndoscopic_iff A.table x h c ep hv cl).mpr ho⟩

end Langlands.Endoscopy.Classification

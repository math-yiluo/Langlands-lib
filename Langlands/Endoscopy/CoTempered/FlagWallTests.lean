import Langlands.Endoscopy.CoTempered.FlagWallProducts
import Langlands.Endoscopy.CoTempered.FlagRatios
import Langlands.Endoscopy.GenericIntertwining.PadicCentralWalls

/-! # Adjacent regularity from independent wall entries -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Aubert.General Plancherel Plancherel.StandardIntertwining MeasureTheory
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization Filter _root_.Topology
open scoped Classical ComplexConjugate

universe u v g y w l
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {b : ℕ+} {k : ℕ}
local notation "Λ" => Parameters b k
local notation "ι" => Sum (Fin b.val) (Fin k)
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type y} [AddCommGroup V] [Module ℂ V]
  {K M : Subgroup G} {σ : Parameters b k → Representation ℂ M V}
  {η : Type w} {std : η → Parabolic G}
attribute [local instance] pairMeasurable FlagLiftProducts.pairBorel

/-- The integral and scalar tests can use separately chosen maps on each
ordered adjacent pair. -/
def WallTests (std : η → Parabolic G) (K : Subgroup G) (σ : Λ → Representation ℂ M V)
    (ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1))
    (R : Λ → LeviParabolic M → LeviParabolic M → ℂ) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    chamberDistance std M P Q = 1 → Nonempty (WallEntry K P Q σ ν R)

namespace WallTests
variable [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {ν : ∀ U W : LeviParabolic M, Measure (WeylQuotient U.N W.N 1)}
  {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {t : Kind} {n : ℕ} {B : Type l} [Field B]
  {C : Conventions.{u,v} F E} {A : ClassicalTits.Frame t n B G}
  {L : Levi t n} {wt : Sum (Fin b.val) (Fin k) → Lattice n}
  {pair : Weight n → Pair.{u,v} F E}
  {cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous}
  (D : Valuations M b k) (π : Representation ℂ M V)
local notation "S₀" => parabolicsWithLevi std M
local notation "d₀" => chamberDistance std M
local notation "r₀" => normalizingFactor std M C (frameWeightData A L wt pair cont)
local notation "π₀" => unramifiedTwist π D.H D.q

variable (form : InvariantPositiveForm π) (hs : IsSmooth π) (hc : IsClosed (M : Set G))
  (height : ∀ P ∈ (parabolicsWithLevi std M), P.HeightData K D.H)
  (chambers : ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M))
  (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
  (reflection : ReflectedBlockPairs C L pair cont)
  (hop : ∀ P ∈ (parabolicsWithLevi std M), ∀ Q ∈ (parabolicsWithLevi std M), ∀ T, separatingLevis std M P Q = {T} →
    ∀ β, β ∈ leviWeights A L T (P.P ⊓ T) ↔ -β ∈ leviWeights A L T (Q.P ⊓ T))

include form hs hc chambers hw reflection hop in
/-- Comparison of the scalar return and compact adjoints only requires the
local tests at distance one. -/
theorem lineTests (W : WallTests std K π₀ ν r₀)
    (flat : ∀ P ∈ S₀, P.HasFlatExtensions K π₀)
    {J : ∀ s, SameLeviFamily M (π₀ s)}
    (mer : SameLeviFamily.MeromorphicOn K S₀ π₀ J)
    (integral : SameLeviFamily.RealizesOn S₀ π₀ ν J) :
    SameLeviFamily.AdjacentLineTests.{g,y,0,max g y,max g y}
      K S₀ d₀ π D.H D.q J r₀ height := by
  intro P hp Q hq hd
  obtain ⟨T⟩ := W P hp Q hq hd
  have tests := T.transfer D π rfl hs hc height hp hq mer integral
  let X : SourceQuotients K S₀ π₀ J r₀ :=
    ⟨mer,ScalarRatio.frame chambers C A L wt pair cont hw (Set.Subset.refl _)⟩
  refine ⟨(X.wallReturn hp hq (height P hp).iwasawa (flat P hp) tests.2).denseOpen, ?_⟩
  intro hι t ht
  let R : OpenSubgroup G := ⟨K, (height P hp).isOpen⟩
  have hR : IsCompact (R : Set G) := (height P hp).compact
  have hadj := SameLeviFamily.ReflectedCompactPair.of_paired
    (μ := RankinSelberg.normalizedCompactOpenHaar R hR) form hs
    (height P hp) (height Q hq) tests.1
  let W := CompactRestriction.Space R hR form
  refine ⟨W, inferInstance, inferInstance, W, inferInstance, inferInstance,
    SameLeviFamily.ReflectedCompactPair.dense_adjointTests (L := R) (hL := hR)
      hadj mer hp hq (height P hp) (height Q hq) ht ?_⟩
  change (separatingLevis std M P Q).ncard = 1 at hd
  obtain ⟨T, hT⟩ := Set.ncard_eq_one.mp hd
  apply dense_univ.mono
  intro a _
  apply Eventually.frequently
  refine Eventually.of_forall fun x => reflection.norm_adjacent wt hT (hop P hp Q hq T hT) ?_
  intro i
  simp [Complex.mul_re, ht]

include form hs hc height chambers hw reflection hop in
/-- A criterion for a common family, invariant under the choice of its
meromorphic representatives. The central condition is needed only if the
mixed parameter has at least two coordinates. -/
theorem adjacent (W : WallTests std K σ ν r₀)
    (ht : σ = π₀) (flat : ∀ P ∈ S₀, P.HasFlatExtensions K σ)
    (regularity : PadicAdjacentRegularityStatement.{u,v,g,y,0,w,l,max g y,max g y})
    (central : PadicCentralWallsStatement.{g,0,w,l})
    (center : ∀ i, wt i ∈ L.splitCenter)
    (compact : ∀ j, Jacquet.Localization.IsLimitOfCompactSubgroups (std j).N)
    (walls : Nontrivial ι → CentralWalls std M D.H A L wt)
    {J : ∀ s, SameLeviFamily M (σ s)}
    (mer : SameLeviFamily.MeromorphicOn K S₀ σ J)
    (integral : SameLeviFamily.RealizesOn S₀ σ ν J) :
    SameLeviFamily.AdjacentNormalization K S₀ d₀ σ J r₀ := by
  subst σ
  let := hc.locallyCompactSpace
  have ho : IsOpen (D.H.ker : Set M) := Subgroup.isOpen_mono
    (show commonNormKernel D.ν ≤ D.H.ker from D.trivial)
    (commonNormKernelTopology M _ D.ν D.continuous).1
  refine regularity std M C A L wt pair cont K π D.H D.q ν J hc ho hs mer integral height ?_
    (lineTests (A := A) (std := std) (wt := wt) (C := C) (pair := pair) (cont := cont) D π form hs hc height chambers hw reflection hop W flat mer integral)
  intro hn
  exact central std M K D.H A L wt center compact height (walls hn)

end WallTests
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

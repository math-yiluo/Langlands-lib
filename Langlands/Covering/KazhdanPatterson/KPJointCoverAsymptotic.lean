import Langlands.Covering.KazhdanPatterson.KPJointCoverWordFactor
import Langlands.Covering.KazhdanPatterson.KPJointCoverPeriodSplit

/-! # Simultaneous factorization of the covering periods -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory RankTwoMoments
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (1+1) 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "X" => LeftQuotient Γ
local notation "Y" => LeftQuotient Δ
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G))

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj hr
  (fun b => Subtype.ext b.property)
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
open Langlands.Analysis.OperatorIdeals
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : MeasurableSpace X := borel _
private local instance : BorelSpace X := ⟨rfl⟩
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
local notation "H" => Lp ℂ 2 δ
local notation "R" => kpSplitCentreQuotientAction D δ hδ


variable {C hδ}

namespace CoverPeriodModel
variable {β : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
    (A : C.CoverPeriodModel hδ β)
local notation "U" => A.unitary
local notation "τ" => A.volume
open Langlands.Analysis Langlands.HarmonicAnalysis Filter
open scoped _root_.InnerProductSpace _root_.Topology
local notation "P" => C.jointCoverBase hδ
private local instance : CompleteSpace P := (C.jointCoverBase_closed hδ).completeSpace_coe
private local instance : T2Space X := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology

open private comm_adjoint from Langlands.Covering.KazhdanPatterson.KPJointCoverPeriodSplit
variable [IsFiniteMeasure δ] {V : Finset (FinitePlace K)}
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n)
local notation "Words" => List ({v // v ∉ V} × ℕ × ℤ)
local notation "W" => fun l : Words => C.jointTameOperator hδ hv (tameLetters l)

/-- Rows for all the left translates of one factor, paired against a
single right row on the rational quotient. -/
structure WordRows (S T : H →L[ℂ] H) where
  k : Words → X → H
  m : X → H
  left : ∀ l, HasPeriodRows U ((W) l * S) (k l)
  right : HasPeriodRows U T m
  comm : Commute (P).starProjection T.adjoint

variable {S T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ}

theorem exists_wordRows [β.IsHaarMeasure]
    (hS : HasTestAction β R S) (hT : HasTestAction β R T) :
    Nonempty (A.WordRows hv S T) := by
  obtain ⟨g,hg⟩ := hT
  obtain ⟨m,hm⟩ := (A.diagonal g hg).exists_periodRows
  have hrows : ∀ l : Words, ∃ k, HasPeriodRows U ((W) l * S) k := by
    intro l
    obtain ⟨f,hf⟩ := C.jointTameOperator_test hδ hv (tameLetters l) hS
    exact (A.diagonal f hf).exists_periodRows
  choose k hk using hrows
  exact ⟨⟨k,m,hk,hm,comm_adjoint g hg⟩⟩

variable {A hv}

/-- The word acts only on the left of the initial product. -/
def WordRows.factorization (F : A.WordRows hv S T) (l : Words) :
    A.Factorization ((W) l * (S * T.adjoint)) :=
  ⟨(W) l * S, T, F.k l, F.m, F.left l, F.right, F.comm, mul_assoc _ _ _⟩

variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]

/-- In a word presentation, it suffices to factor the operator of the empty
word and expand the complementary pairings of the resulting simultaneous rows. -/
theorem WordRows.spectralAsymptotic (F : A.WordRows hv S T)
    (hβ : C.ProjectionMeasure (δ₀) β)
    {B : ℝ → Set Y} (hm : ∀ i, MeasurableSet (B i)) (hb : ∀ i, IsCompact (B i))
    (ho : Tendsto (fun i => ordinaryPeriodMeasure K 1 (B i)ᶜ) atTop (𝓝 0))
    {k : Words → M → ℂ} {z : ℂ} {t : Words → ℂ}
    (hp : C.JointCoverPresentation hδ V hv β k z t)
    (h0 : ∀ v, (S * T.adjoint) v = ∫ g, k [] g • R g v ∂β)
    (he : SpectralAsymptotic V 0 (fun i l => (jointMomentScale V l * z) *
      (F.factorization l).remainder (B i))) :
    SpectralAsymptotic V t (fun i l => (jointMomentScale V l * z) * C.coveringPeriod (k l) (B i)) := by
  obtain ⟨J,hJ,hk⟩ := hp
  have hnil : (W) [] = 1 := rfl
  have hbase : J = S * T.adjoint := by
    have h := (hk []).2.2.1
    change ∀ v, ((W) [] * J) v = _ at h
    rw [hnil, one_mul] at h
    ext1 v
    exact (h v).trans (h0 v).symm
  subst J
  let f : Words → C_c(M, ℂ) := fun l => ⟨⟨k l, (hk l).1⟩, (hk l).2.1⟩
  have ht : t = fun l => (jointMomentScale V l * z) * operatorTrace
      (C.jointCoverDiscrete hδ ((W) l * (S * T.adjoint))) := funext fun l => (hk l).2.2.2
  rw [ht]
  exact CoverPeriodModel.spectralAsymptotic V hβ hm hb ho F.factorization f
    (fun l => (hk l).2.2.1) (fun l => C.jointCoverDiscrete_traceClass hδ hJ ((W) l))
    (fun l => jointMomentScale V l * z) he

end CoverPeriodModel
end Langlands.KazhdanPatterson.KPTraceCoverData

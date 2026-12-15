import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWordSystem
import Langlands.Covering.KazhdanPatterson.KPTraceWordComparison

/-! # Isolation of a linear class from central product traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

open Langlands.Unramified Langlands.Correspondence KPSphericalCuspidalFamily
open scoped Classical
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K (r+1) →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction D ν hν

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}
  {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)

variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}
variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [DiscreteTopology Γ]
  (hC : IsKPSectorExpansion hν ε Ω C)
  (hε : ∀ a, Ω ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a)
  (hw : ∀ (z : Subgroup.center D.cocycle.Extension)
    (y : Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)),
    QuotientGroup.mk' (kpSplitCentreLift D) z.val = y.val → t.ω y = Ω z)
variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure]
  [DiscreteTopology (Γ.subgroupOf (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (r+1) γ)

variable [CompactSpace (AdeleQuotient K)] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "I" => kpTraceLinearIndex r V
local notation "P" => W → Eigenvalues (r + 1)
local notation "e" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ :
    W ↪ KTheory.NumberFieldPlace K)
local notation "J" => Fin (r+2)

/-- Each linear word sum equals a fixed multiple of a central product trace.
The factors of the latter are prescribed by the local subwords at a finite
set containing the letters, and agree with the reference elsewhere. -/
def HasKPSectorWordTraces (hν : IsKPQuotientRightInvariant D σ ν) (t : KPTraceCentralTest Γ)
    (dg : Measure M) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (F : ∀ i, (D.localCocycle i).Extension → ℂ)
    (f : ∀ w : W, List (J × Bool) → (D.localCocycle (Sum.inl w.val)).Extension → ℂ)
    (a : I → ℂ) (d : ℂ) : Prop :=
  ∀ l : List (W × J × Bool), ∃ (S : Finset W) (F' : ∀ i, (D.localCocycle i).Extension → ℂ) (z : ℂ),
    (∀ x ∈ l, x.1 ∈ S) ∧ (∀ i ∉ S.map e, F' i = F i) ∧
    (∀ w ∈ S, F' (Sum.inl w.val) = f w (kpWordAt w l)) ∧ HasKPSectorTrace hν t dg F' z ∧
    HasSum (fun i : I => a i * (l.map (heckeLetters (kpLinearParameters r V i.val))).prod) (d * z)

variable {f : ∀ w : {v // v ∉ V}, List (Fin (r+2) × Bool) → (D.localCocycle (Sum.inl w.val)).Extension → ℂ}
  {a : kpTraceLinearIndex r V → ℂ} {d : ℂ} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

include hOpen hπ hA hC hε hw hσ

/-- The word trace equalities give a moment comparison on the entire sector.
Only nonzero diagonal coefficients enter the uniform bound. -/
theorem HasKPSectorWordTraces.comparison (h : HasKPSectorWordTraces hν t dg F f a d)
    (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F)
    (u : Submodule ℂ H → P)
    (hu : ∀ w : W, IsKPTameWordSystem hν ε (.inl w.val) (F (.inl w.val)) (f w)
      (fun X => standardHeckeScalar (CompletionPadic.padicField w.val) (u X w))) :
    kpTraceWordComparison (fun j : C => u j.val) a (fun j => d * kpDiscreteTraceWeight C T j.val) := by
  constructor
  · obtain ⟨hb,_⟩ := hT.sectorWeights (Nat.succ_ne_zero _) hOpen hπ hA hC hε hw ht hp
    intro w k
    obtain ⟨B,hB⟩ := (hu w).2 k
    refine ⟨B,fun j hn => ?_⟩
    have hx := (hC.1 j.val j.property).1
    apply hB j.val hx
    obtain ⟨hm,hi,_,hz,_⟩ := (hu w).1 j.val hx []
    obtain ⟨_,_,_,_,_,_,μ,_,_⟩ := hz
    exact hb.liftedSupport (Nat.succ_ne_zero _) hOpen hπ hA hσ j (right_ne_zero_of_mul hn)
      (.inl w.val) hm μ hi
  intro l
  obtain ⟨S,F',z,hS,hoff,hon,hz,ha⟩ := h l
  refine ⟨_,ha,?_⟩
  let s := fun (j : C) (w : W) => standardHeckeScalar (CompletionPadic.padicField w.val) (u j.val w)
  have hs := hT.wordMoment (Nat.succ_ne_zero _) hOpen hπ hA hC hε hw hσ ht hp e s l S hS hoff
    (fun j w hw' => by
      change IsKPSupportedReplacement _ _ (.inl w.val) _ (F' (.inl w.val)) _
      rw [hon w hw']
      exact (hu w).1 j.val (hC.1 j.val j.property).1 _) hz
  exact (hs.mul_left d).congr_fun fun _ => mul_assoc _ _ _

open Langlands.TraceFormula CompletionPadic
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- The sum of scaled diagonal coefficients with the outside parameters of
a given linear class is its linear coefficient. -/
theorem HasKPSectorWordTraces.fiber (h : HasKPSectorWordTraces hν t dg F f a d)
    (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F)
    (u : Submodule ℂ H → P)
    (hu : ∀ w : W, IsKPTameWordSystem hν ε (.inl w.val) (F (.inl w.val)) (f w)
      (fun X => standardHeckeScalar (CompletionPadic.padicField w.val) (u X w))) (i : I) :
    HasSum (fun j : kpTraceFiber (kpTraceSatakeFamily (fun j : C => u j.val)) i =>
      d * kpDiscreteTraceWeight C T j.val.val) (a i) :=
  (h.comparison hOpen hπ hA hC hε hw hσ hT ht hp u hu).fiber i

end Langlands.KazhdanPatterson

import Langlands.Covering.KazhdanPatterson.KPCosocleProductInduction
import Langlands.Covering.KazhdanPatterson.KPDiscreteProductTrace
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof
import Langlands.Representation.Character.TraceSupportQuotient

/-! # From tempered traces to all genuine irreducible traces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory HarmonicAnalysis
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_inl inl)

attribute [local instance] trivialCoefficientAction

/-- Vanishing of the traces of all genuine admissible irreducible representations. -/
def KPGenuineTraceVanishing {E A : Type} [Group E] [CommGroup A]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
    [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E]
    (ι : A →* E) (ε : FaithfulCoefficientCharacter A) (μ : Measure E) [μ.IsHaarMeasure]
    (f : SchwartzBruhat E) : Prop :=
  ∀ X : GenuineSmoothRep.{0,0,0} ι ε, X.obj.IsIrreducible → ∀ hx : X.obj.IsAdmissible,
    Character.distribution μ X.obj.representation hx f = 0

set_option maxHeartbeats 4500000 in
/-- In the Hilbert family, tempered trace vanishing implies genuine trace vanishing
in every positive rank. -/
theorem KPTemperedTraceVanishing.genuineFamily
    (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ)
      (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
      (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
    let G : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F) :=
      fun s => (K s).pointwiseMul (determinantTwist H c)
    ∀ (D : ∀ s, LocalSplitData (projection (G s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (r : ℕ), 0 < r →
      letI := (D r).topology
      letI := (D r).isTopologicalGroup
      letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
      letI := (D r).locallyCompactSpace
      letI := LocalFieldTopology.generalLinear_t2Space F r
      letI := (D r).t2Space
      letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
      letI := (D r).totallyDisconnectedSpace
      letI : MeasurableSpace (G r).Extension := borel (G r).Extension
      letI : BorelSpace (G r).Extension := ⟨rfl⟩
      ∀ (μ : Measure (G r).Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat (G r).Extension),
        KPTemperedTraceVanishing μ f → KPGenuineTraceVanishing (inl (G r)) ε μ f := by
  intro K G D ε r hr
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let := (D r).locallyCompactSpace
  let := LocalFieldTopology.generalLinear_t2Space F r
  let := (D r).t2Space
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  let := (D r).totallyDisconnectedSpace
  let : MeasurableSpace (G r).Extension := borel (G r).Extension
  let : BorelSpace (G r).Extension := ⟨rfl⟩
  intro μ _ f ht
  let C (Y : SmoothRep.{0,0,0} ℂ (G r).Extension) :=
    ∀ hy : Y.IsAdmissible, Character.distribution μ Y.representation hy f = 0
  apply induction_of_cosocleProduct hζ H hH hn hA c hc ψ hψ D ε hr C
  intro d ω P X hP hp hl hhead ih hx
  have hs : Character.TraceSupportedOn μ f P.obj X.obj := by
    intro Y hy hirr hsub hne
    exact (ih Y hirr hsub).resolve_right (fun hz => hne (hz hy))
  obtain ⟨-, q, hq, -⟩ := hhead
  apply hs.quotient μ f hp hl hx q hq
  rcases hP with ⟨hpos, π, hπ, m, τ, hτ, ⟨e⟩⟩ | ⟨hz, -⟩
  · apply KPTemperedTraceVanishing.discreteProduct F n hζ hn hA H hH c hc ψ hψ D ε r d.shape
      hpos π ω P _ ⟨m, τ, hτ, ⟨e.symm⟩⟩ μ f ht hp
    intro i
    obtain ⟨χ, hχ⟩ := hπ i
    constructor
    · obtain ⟨_, _, _, hi⟩ := hχ
      exact hi.1
    · intro ν hν
      exact @kpSegmentEssentialSquareIntegrability F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ D ε
        (d.segments i) ν hν χ (π i) hχ
  · exact ((d.length_pos_of_degree_pos hr).ne' hz).elim

end Langlands.KazhdanPatterson

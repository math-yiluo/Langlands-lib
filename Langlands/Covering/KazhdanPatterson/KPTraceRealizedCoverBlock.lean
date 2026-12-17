import Langlands.Covering.KazhdanPatterson.KPTraceDistributionBlock
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedRemoval
import Langlands.Covering.KazhdanPatterson.KPFixedCentreComponents
import Langlands.Representation.Unitary.CentralCharacterProof

/-! # Local trace models for the finite covering factors -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Covering.GenuineAutomorphic Langlands.HarmonicAnalysis
open scoped Classical NNReal KPTracePlace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Y" => KTheory.NumberFieldPlace K
local notation "B" => fun i => NormalizedTwoCocycle.Extension (C.datum.localCocycle i)
local notation "j" => fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "E" => fun v => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

/-- Choose a single genuine model whose trace works for every test and whose
unitary central character is the restriction of the given global character. -/
theorem realizedTerm {v : Global.FinitePlace K} (d : C.Component v) (Ω : Z →* ℂˣ) :
    letI := C.topology
    letI : TopologicalSpace (E v) := d.D.topology
    letI : IsTopologicalGroup (E v) := d.D.isTopologicalGroup
    letI : T2Space (E v) := inferInstanceAs (T2Space (C.tracePlace d).E)
    letI : LocallyCompactSpace (E v) := inferInstanceAs (LocallyCompactSpace (C.tracePlace d).E)
    letI : TotallyDisconnectedSpace (E v) := inferInstanceAs (TotallyDisconnectedSpace (C.tracePlace d).E)
    letI : MeasurableSpace (E v) := borel _
    letI : BorelSpace (E v) := ⟨rfl⟩
    letI μ : Measure (E v) := (C.tracePlace d).ν
    letI : μ.IsHaarMeasure := inferInstanceAs (C.tracePlace d).ν.IsHaarMeasure
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    HasKPCentralAction ν hν Ω X →
    ∃ a : (C.tracePlace d).Term,
      IsKPL2RightTranslationIsotypic ν hν a.L.obj.representation (j v) X ∧
      a.χ.character = Ωᵥ v Ω ∧ ∀ x : (C.tracePlace d).Test,
        kpIsotypicCharacter (G := E v) μ hν (j v) X x.2 = (C.tracePlace d).cover a x := by
  let := C.topology
  let : TopologicalSpace (E v) := d.D.topology
  let : IsTopologicalGroup (E v) := d.D.isTopologicalGroup
  let : T2Space (E v) := inferInstanceAs (T2Space (C.tracePlace d).E)
  let : LocallyCompactSpace (E v) := inferInstanceAs (LocallyCompactSpace (C.tracePlace d).E)
  let : TotallyDisconnectedSpace (E v) := inferInstanceAs (TotallyDisconnectedSpace (C.tracePlace d).E)
  let : MeasurableSpace (E v) := borel _
  let : BorelSpace (E v) := ⟨rfl⟩
  let μ : Measure (E v) := (C.tracePlace d).ν
  let : μ.IsHaarMeasure := inferInstanceAs (C.tracePlace d).ν.IsHaarMeasure
  intro ν hν hfin X hX hz
  obtain ⟨U,_,_,π,ha,his,hi⟩ := C.exists_finiteTraceModel v (C.isHomeomorph_twisted v d.D) ν hν hfin X hX
  obtain ⟨hu,hg⟩ := kpTraceIsotypic C v hX π his hi
  obtain ⟨χ⟩ := unitarizableCentralCharacter π ha hi hu
  let a : (C.tracePlace d).Term := ⟨⟨SmoothRep.of π ha.1,hg⟩,ha,hi,χ⟩
  refine ⟨a,his,?_,?_⟩
  · have hact := hz.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hi
    have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hi
    have : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (E v)) π.asModule
    obtain ⟨x,hx⟩ := exists_ne (0 : U)
    exact MonoidHom.ext fun z => Units.ext (smul_left_injective ℂ hx ((χ.acts z x).symm.trans (hact z x)))
  · intro x
    exact DFunLike.congr_fun (kpIsotypicCharacter_eq μ ha his hi) x.2

variable (V : Finset (Global.FinitePlace K)) (d : ∀ z : V, C.Component z.val)
local notation "W" => {w // w ∉ V}
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : Y)

/-- A uniform nonzero multiple of a product of genuine local traces represents
all finite factors in the block, using the same terms for every test. -/
def RealizedCoverBlockStatement : Prop :=
  ∀ (Ω : Z →* ℂˣ) (T₀ T : Finset (Global.FinitePlace K))
    (hv : ∀ w : W, i₀ w.val ∈ kpNumberFieldTamePlaces (K := K) n)
    (δ : ∀ w : W, E w.val →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion)
    (hδ : C.CorrectedPlaces Ω V T₀ hv δ), T₀ ⊆ T →
  ∀ [∀ i : Y, MeasurableSpace (Subgroup.center (B i))]
    (p : ∀ i : Y, Measure (Subgroup.center (B i))) (b : V → ℝ≥0), (∀ z, 0 < b z) →
  letI := C.topology
  letI := C.group
  ∀ [∀ i : Y, BorelSpace (Subgroup.center (B i))] [∀ i, (p i).IsHaarMeasure],
  ∃ (l : ℕ) (v : Fin l ↪ Y), (∀ i, v i ∉ kpArchimedeanPlaces K) ∧
    (∀ w ∈ T, Sum.inl w ∈ Set.range v) ∧
  ∃ (D : ∀ i, C.TraceChart (v i)) (a : ℂ), a ≠ 0 ∧
  ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
    {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A), HasKPCentralAction ν hν Ω X.val →
  ∃ q : ∀ z : V, (C.tracePlace (d z)).Term,
    (∀ z : V, IsKPL2RightTranslationIsotypic ν hν (q z).L.obj.representation (j z.val) X.val ∧
      (q z).χ.character = Ωᵥ z.val Ω) ∧
    ∀ (x : ∀ z : V, (C.tracePlace (d z)).Test) (u : ∀ i : Y, B i → ℂ),
    (∀ z : V, u (i₀ z.val) = C.selectedCover (d z) (b z) (x z)) →
    (∀ w : W, u (i₀ w.val) = C.correctedCoverUnit w.val (p (i₀ w.val)) (hδ.2.2 w).1.equiv) →
    C.DistributionBlock v D hν X.val u (a * ∏ z : V, (C.tracePlace (d z)).cover (q z) (x z))

theorem realizedCoverBlock : C.RealizedCoverBlockStatement V d := by
  intro Ω T₀ T hv δ hδ hT _ p b hb
  let := C.topology
  let := C.group
  intro _ _
  let : ∀ z : V, TopologicalSpace (E z.val) := fun z => (d z).D.topology
  let : ∀ z : V, IsTopologicalGroup (E z.val) := fun z => (d z).D.isTopologicalGroup
  let : ∀ z : V, T2Space (E z.val) := fun z => inferInstanceAs (T2Space (C.tracePlace (d z)).E)
  let : ∀ z : V, LocallyCompactSpace (E z.val) := fun z =>
    inferInstanceAs (LocallyCompactSpace (C.tracePlace (d z)).E)
  let : ∀ z : V, TotallyDisconnectedSpace (E z.val) := fun z =>
    inferInstanceAs (TotallyDisconnectedSpace (C.tracePlace (d z)).E)
  let : ∀ z : V, MeasurableSpace (E z.val) := fun _ => borel _
  let : ∀ z : V, BorelSpace (E z.val) := fun _ => ⟨rfl⟩
  let μ : ∀ z : V, Measure (E z.val) := fun z => (C.tracePlace (d z)).ν
  let : ∀ z : V, (μ z).IsHaarMeasure := fun z => inferInstanceAs (C.tracePlace (d z)).ν.IsHaarMeasure
  obtain ⟨l,v,hv',hsub,D,a,ha,h⟩ := hδ.exists_distributionBlock C (V := V) hT μ p b hb
    (fun z => C.isHomeomorph_twisted z.val (d z).D)
  refine ⟨l,v,hv',hsub,D,a,ha,?_⟩
  intro ν hν _ A X hz
  let ht := fun z : V => C.realizedTerm (d z) Ω hν X.property.2.1 hz
  let q := fun z : V => (ht z).choose
  have hq := fun z : V => (ht z).choose_spec
  refine ⟨q, fun z => ⟨(hq z).1,(hq z).2.1⟩,?_⟩
  intro x u hx hu
  let f : ∀ z : V, SchwartzBruhat (E z.val) := fun z => (x z).2
  have he : C.isotypicProduct (V := V) μ hν X.val f =
      ∏ z : V, (C.tracePlace (d z)).cover (q z) (x z) := by
    dsimp only [isotypicProduct]
    refine Finset.prod_congr rfl ?_
    intro z _
    exact (hq z).2.2 (x z)
  refine (congrArg (fun s => C.DistributionBlock v D hν X.val u (a * s)) he).mp ?_
  refine h hν X f u ?_ hu
  intro z
  exact hx z

end Langlands.KazhdanPatterson.KPTraceCoverData

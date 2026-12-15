import Langlands.Covering.KazhdanPatterson.KPWeightedTraceDiscreteness
import Langlands.Covering.KazhdanPatterson.KPTraceSlice
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair

/-! # Finiteness and discreteness from a product comparison -/

noncomputable section
namespace Langlands.KazhdanPatterson
open MeasureTheory Filter _root_.Topology HarmonicAnalysis JacquetLanglands BaseChange
open Hecke.TestFunction
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open private trace_prod_update from Langlands.Covering.KazhdanPatterson.KPTraceSlice
attribute [local instance] trivialCoefficientAction

private theorem integral_slice {T ι : Type} [Fintype T] (X : T → Type) (L : ∀ v, X v → ℂ)
    (R : ι → ∀ v, X v → ℂ) (A : ℂ)
    (h : ∀ x : ∀ v, X v, HasSum (fun i => ∏ v, R i v (x v)) (A * ∏ v, L v (x v)))
    (i : ι) (hx : ∀ v, ∃ (x : X v) (d : ι → ℕ), 0 < d i ∧ ∀ j, R j v x = (d j : ℂ))
    (w : T) : ∃ (m : ι → ℕ) (B : ℂ), 0 < m i ∧
      ∀ y : X w, HasSum (fun j => (m j : ℂ) * R j w y) (B * L w y) := by
  classical
  choose x d hd he using hx
  refine ⟨fun j => ∏ v ∈ Finset.univ.erase w, d v j, A * ∏ v ∈ Finset.univ.erase w, L v (x v),
    Finset.prod_pos (fun v _ => hd v),?_⟩
  intro y
  have hs := h (Function.update x w y)
  simp_rw [trace_prod_update,he] at hs
  simpa only [Nat.cast_prod,mul_assoc] using hs

private theorem small_integer_test {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {ι : Type} (ρ : ι → SmoothRep.{0,0,0} ℂ G)
    (hρ : ∀ j, (ρ j).IsAdmissible) (i : ι) (hi : (ρ i).representation.IsIrreducible)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (ft : SchwartzBruhat G) (d : ι → ℕ), (∀ y, ft y ≠ 0 → y ∈ U) ∧ 0 < d i ∧
      ∀ j, Character.distribution μ (ρ j).representation (hρ j) ft = (d j : ℂ) := by
  have : Nontrivial (ρ i) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (ρ i).representation.asModule
  obtain ⟨x,hx⟩ := exists_ne (0 : ρ i)
  obtain ⟨L,hL⟩ := (ρ i).isSmooth x
  obtain ⟨K,hK,hsub⟩ := compactOpenSubgroupBasis G _ (inter_mem hU L.mem_nhds_one)
  let u := (μ.real (K : Set G) : ℂ)
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨K.isOpen.measure_ne_zero μ ⟨1,K.one_mem⟩,hK.measure_lt_top.ne⟩)
  refine ⟨u⁻¹ • subgroupIndicator K hK, fun j => Module.finrank ℂ
    (fixedVectors (ρ j).representation K.toSubgroup), ?_, ?_, ?_⟩
  · intro y hy
    by_cases h : y ∈ K
    · exact (hsub h).1
    · exact (hy (show u⁻¹ • (subgroupIndicator K hK y) = 0 from by
        rw [show subgroupIndicator K hK y = 0 from Set.indicator_of_notMem h _,smul_zero])).elim
  · have := (hρ i).2 K
    have hk : x ∈ fixedVectors (ρ i).representation K.toSubgroup := by
      rw [fixedVectors, Representation.mem_invariants] at hL ⊢
      exact fun l => hL ⟨l.val,(hsub l.property).2⟩
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x,hk⟩,fun h => hx (congrArg Subtype.val h)⟩
  · intro j
    rw [map_smul,smul_eq_mul,Character.distribution_subgroupIndicator μ (ρ j).representation (hρ j) K hK,
      inv_mul_cancel_left₀ hu]

set_option maxHeartbeats 3000000 in
def KPDiscreteTraceFamilyStatement : Prop :=
  ∀ (T : Type) [Fintype T] (F : T → Type) [∀ v, Field (F v)] [∀ v, ValuativeRel (F v)]
    [∀ v, TopologicalSpace (F v)] [∀ v, IsNonarchimedeanLocalField (F v)] [∀ v, CharZero (F v)]
    (r n : ℕ) [NeZero n] [∀ v, Fintype (rootsOfUnity n (F v))]
    (hn : ∀ v, (n : F v) ≠ 0) (hζ : ∀ v, (primitiveRoots n (F v)).Nonempty)
    (κ : ∀ v, CentralTwoCocycle (GeneralLinear (r+1) (F v)) (rootsOfUnity n (F v)))
    (H : ∀ v, (F v)ˣ →* (F v)ˣ →* rootsOfUnity n (F v)) (c : ℤ),
    (∀ v, H v = KTheory.hilbertNormResiduePairing (hζ v) ∨
      H v = (KTheory.hilbertNormResiduePairing (hζ v))⁻¹) →
    let σ := fun v => (κ v).pointwiseMul (determinantTwist (H v) c)
    (∀ v (t u : Fin (r+1) → (F v)ˣ), σ v (diagonalUnits t, diagonalUnits u) =
      torusPairing (H v) c t u) →
    ∀ D : ∀ v, LocalSplitData (projection (σ v)),
    letI : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
    letI : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (D v).isTopologicalGroup
    letI : ∀ v, T2Space (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_t2Space (F v) (r+1)
    letI : ∀ v, LocallyCompactSpace (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_locallyCompactSpace (F v) (r+1)
    letI : ∀ v, TotallyDisconnectedSpace (GeneralLinear (r+1) (F v)) := fun v =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace (F v) (r+1)
    letI : ∀ v, T2Space (σ v).Extension := fun v => (D v).t2Space
    letI : ∀ v, LocallyCompactSpace (σ v).Extension := fun v => (D v).locallyCompactSpace
    letI : ∀ v, TotallyDisconnectedSpace (σ v).Extension := fun v => (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (σ v).Extension := fun _ => borel _
    letI : ∀ v, BorelSpace (σ v).Extension := fun _ => ⟨rfl⟩
    letI : ∀ v, MeasurableSpace (GeneralLinear (r+1) (F v)) := fun _ => borel _
    letI : ∀ v, BorelSpace (GeneralLinear (r+1) (F v)) := fun _ => ⟨rfl⟩
    ∀ [∀ v, MeasurableSpace (F v)ˣ] [∀ v, BorelSpace (F v)ˣ]
      [∀ v, MeasurableSpace (Subgroup.center (σ v).Extension)]
      [∀ v, BorelSpace (Subgroup.center (σ v).Extension)]
      (μZ : ∀ v, Measure (F v)ˣ) [∀ v, (μZ v).IsHaarMeasure]
      (νZ : ∀ v, Measure (Subgroup.center (σ v).Extension)) [∀ v, (νZ v).IsHaarMeasure]
      (ε : ∀ v, FaithfulCoefficientCharacter (rootsOfUnity n (F v)))
      (μ : ∀ v, Measure (GeneralLinear (r+1) (F v))) [∀ v, (μ v).IsHaarMeasure]
      (ν : ∀ v, Measure (σ v).Extension) [∀ v, (ν v).IsHaarMeasure]
      (π : ∀ v, SmoothRep.{0,0,0} ℂ (GeneralLinear (r+1) (F v)))
      (hπ : ∀ v, IsSquareIntegrable (π v).representation), (∀ v, (π v).representation.IsIrreducible) →
    ∀ (ι : Type) (ρ : ι → ∀ v, KPGenuineSmoothRep.{0,0} (σ v) (D v).topology (ε v))
      (hρ : ∀ i v, (ρ i v).obj.IsAdmissible), (∀ i v, (ρ i v).obj.representation.IsIrreducible) →
      (∀ i v, Nonempty (UnitaryCentralCharacter (ρ i v).obj.representation)) → ∀ A : ℂ,
    (∀ (f : ∀ v, SchwartzBruhat (GeneralLinear (r+1) (F v))) (ft : ∀ v, SchwartzBruhat (σ v).Extension),
      (∀ v (ω : (F v)ˣ →* ℂˣ), IsOpen (ω.ker : Set (F v)ˣ) →
        AreKPCentralAverageMatching (hn v) (κ v) (H v) c (ε v) (μZ v) (νZ v) ω (f v) (ft v)) →
      HasSum (fun i => ∏ v, Character.distribution (ν v) (ρ i v).obj.representation (hρ i v) (ft v))
        (A * ∏ v, Character.distribution (μ v) (π v).representation (hπ v).isAdmissible (f v))) →
    let Q := fun v => (σ v).Extension ⧸ Subgroup.center (σ v).Extension
    letI : ∀ v, MeasurableSpace (Q v) := fun v => borel (Q v)
    letI : ∀ v, BorelSpace (Q v) := fun _ => ⟨rfl⟩
    ∀ (η : ∀ v, Measure (Q v)) [∀ v, (η v).IsHaarMeasure],
      Finite ι ∧ ∀ i v, (ρ i v).obj.IsSquareIntegrableModuloCenter (η v)

set_option maxHeartbeats 6000000 in
theorem kpDiscreteTraceFamily : KPDiscreteTraceFamilyStatement := by
  classical
  intro T _ F _ _ _ _ _ r n _ _ hn hζ κ H c hH σ hτ D
  let : ∀ v, TopologicalSpace (σ v).Extension := fun v => (D v).topology
  let : ∀ v, IsTopologicalGroup (σ v).Extension := fun v => (D v).isTopologicalGroup
  let : ∀ v, T2Space (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_t2Space (F v) (r+1)
  let : ∀ v, LocallyCompactSpace (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_locallyCompactSpace (F v) (r+1)
  let : ∀ v, TotallyDisconnectedSpace (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace (F v) (r+1)
  let : ∀ v, T2Space (σ v).Extension := fun v => (D v).t2Space
  let : ∀ v, LocallyCompactSpace (σ v).Extension := fun v => (D v).locallyCompactSpace
  let : ∀ v, TotallyDisconnectedSpace (σ v).Extension := fun v => (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (σ v).Extension := fun _ => borel _
  let : ∀ v, BorelSpace (σ v).Extension := fun _ => ⟨rfl⟩
  let : ∀ v, MeasurableSpace (GeneralLinear (r+1) (F v)) := fun _ => borel _
  let : ∀ v, BorelSpace (GeneralLinear (r+1) (F v)) := fun _ => ⟨rfl⟩
  intro _ _ _ _ μZ _ νZ _ ε μ _ ν _ π hπ hi ι ρ hρ hir hu A hcomp
  let Q := fun v => (σ v).Extension ⧸ Subgroup.center (σ v).Extension
  let : ∀ v, MeasurableSpace (Q v) := fun v => borel (Q v)
  let : ∀ v, BorelSpace (Q v) := fun _ => ⟨rfl⟩
  intro _ η _
  let : ∀ v, NonarchimedeanGroup (GeneralLinear (r+1) (F v)) := fun v =>
    LocalFieldTopology.generalLinear_nonarchimedean (F v) _
  let : ∀ v, NonarchimedeanGroup (σ v).Extension := fun v => (D v).nonarchimedeanGroup
  let R := fun i v => Character.distribution (ν v) (ρ i v).obj.representation (hρ i v)
  let L := fun v => Character.distribution (μ v) (π v).representation (hπ v).isAdmissible
  let pair := fun v (m : Measure (Subgroup.center (σ v).Extension))
      (f : SchwartzBruhat (GeneralLinear (r+1) (F v))) (ft : SchwartzBruhat (σ v).Extension) =>
    ∀ ω : (F v)ˣ →* ℂˣ, IsOpen (ω.ker : Set (F v)ˣ) →
      AreKPCentralAverageMatching (hn v) (κ v) (H v) c (ε v) (μZ v) m ω f ft
  have rescale (m : ∀ v, Measure (Subgroup.center (σ v).Extension)) (hm : ∀ v, (m v).IsHaarMeasure) :
      ∃ B : ℂ, ∀ (f : ∀ v, SchwartzBruhat (GeneralLinear (r+1) (F v)))
        (ft : ∀ v, SchwartzBruhat (σ v).Extension), (∀ v, pair v (m v) (f v) (ft v)) →
        HasSum (fun i => ∏ v, R i v (ft v)) (B * ∏ v, L v (f v)) := by
    let a := fun v => Measure.haarScalarFactor (m v) (νZ v)
    have ha (v : T) : 0 < a v ∧ m v = a v • νZ v := by
      have := LocalFieldTopology.generalLinear_secondCountableTopology (F v) (r+1)
      have : Finite (projection (σ v)).ker := finite_ker_projection (σ v) (hn v)
      have : SecondCountableTopology (σ v).Extension :=
        (D v).secondCountableTopology (projection_surjective (σ v))
      have hz : IsClosed (Subgroup.center (σ v).Extension : Set (σ v).Extension) := by
        rw [Subgroup.coe_center, ← Set.centralizer_univ]; exact Set.isClosed_centralizer _
      have : LocallyCompactSpace (Subgroup.center (σ v).Extension) := hz.locallyCompactSpace
      have : SecondCountableTopology (Subgroup.center (σ v).Extension) :=
        Topology.IsEmbedding.subtypeVal.secondCountableTopology
      exact ⟨Measure.haarScalarFactor_pos_of_isHaarMeasure _ _,Measure.isMulLeftInvariant_eq_smul _ _⟩
    let b := ∏ v, (a v : ℂ)
    have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => by exact_mod_cast (ha v).1.ne'
    refine ⟨b⁻¹ * A,?_⟩
    intro f ft hp
    have hsum := hcomp f (fun v => (a v : ℂ) • ft v) (by
      intro v ω ho ωt hε hω y hy
      have heq : centerAverage (νZ v) ωt ((a v : ℂ) • ft v : SchwartzBruhat (σ v).Extension) =
          centerAverage (m v) ωt (ft v) := by
        rw [(ha v).2]
        exact kpTrace_centerAverage_rescale (νZ v) (a v) ωt (ft v)
      rw [heq]
      exact hp v ω ho ωt hε hω y hy)
    have hsum' : HasSum (fun i => b * ∏ v, R i v (ft v)) (A * ∏ v, L v (f v)) := by
      simpa only [map_smul,smul_eq_mul,Finset.prod_mul_distrib,b,R,L] using hsum
    simpa only [inv_mul_cancel_left₀ hb,mul_assoc] using hsum'.mul_left b⁻¹
  choose m hm hdisc using fun v => kpWeightedTraceDiscreteness (hn v) (hζ v) (κ v) (H v) c
    (hH v) (hτ v) (D v) (μZ v)
  have hs (i : ι) (w : T) : (ρ i w).obj.IsSquareIntegrableModuloCenter (η w) := by
    let X := fun v => {x : SchwartzBruhat (GeneralLinear (r+1) (F v)) × SchwartzBruhat (σ v).Extension //
      pair v (m v) x.1 x.2}
    obtain ⟨B,hB⟩ := rescale m hm
    have ht (v : T) : ∃ (x : X v) (d : ι → ℕ), 0 < d i ∧ ∀ j, R j v x.val.2 = (d j : ℂ) := by
      obtain ⟨U,hU,hpair⟩ := (hdisc v (ε v) (μ v) (ν v)).1
      obtain ⟨ft,d,hft,hd,he⟩ := small_integer_test (ν v) (fun j => (ρ j v).obj) (fun j => hρ j v)
        i (hir i v) hU
      obtain ⟨f,hf⟩ := hpair ft hft
      exact ⟨⟨(f,ft),hf⟩,d,hd,he⟩
    obtain ⟨d,C,hd,hc⟩ := integral_slice X (fun v x => L v x.val.1) (fun j v x => R j v x.val.2) B
      (fun x => hB (fun v => (x v).val.1) (fun v => (x v).val.2) (fun v => (x v).property)) i ht w
    exact (hdisc w (ε w) (μ w) (ν w)).2 (η w) (π w) (hπ w) (hi w) ι (fun j => ρ j w)
      (fun j => hρ j w) d C (fun f ft hf => hc ⟨(f,ft),hf⟩) i hd (hu i w)
  refine ⟨?_,hs⟩
  obtain ⟨p,hp,hfin⟩ := kpPrincipalTraceFamily T F r n hn hζ κ H c hH hτ D μZ
  obtain ⟨B,hB⟩ := rescale p hp
  have hsub (v : T) : ∃ S : OpenSubgroup (σ v).Extension, IsCompact (S : Set (σ v).Extension) ∧
      Set.InjOn (projection (σ v)) (S : Set (σ v).Extension) := by
    obtain ⟨N,hN,h1,hinj⟩ := (D v).isLocalHomeomorph_projection.isLocallyInjective 1
    obtain ⟨S,hS,hSN⟩ := compactOpenSubgroupBasis (σ v).Extension _ (hN.mem_nhds h1)
    exact ⟨S,hS,hinj.mono hSN⟩
  choose S hS using hsub
  exact (hfin ε μ ν (fun v => (π v : Type)) (fun v => (π v).representation) hπ hi ι
    (fun i v => ((ρ i v).obj : Type)) (fun i v => (ρ i v).obj.representation) hρ B hB S hS).2 η
    (fun i v => ⟨hir i v,hρ i v,hs i v⟩)

end Langlands.KazhdanPatterson

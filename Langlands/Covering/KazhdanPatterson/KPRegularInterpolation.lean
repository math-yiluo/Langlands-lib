import Langlands.Covering.KazhdanPatterson.KPRegularTraceCutoff

/-! # Exact interpolation of covering traces on regular tests -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution JacquetLanglands
open Filter _root_.Topology KTheory GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : rootsOfUnity n F →* ℂˣ)

local notation "E" => σ.Extension

/-- The subspace of anti-genuine tests supported above regular semisimple matrices. -/
def kpRegularTestSpace : letI := D.topology
    Submodule ℂ (SchwartzBruhat E) := by
  let := D.topology
  refine {
    carrier := {f | IsAntiGenuine (inl σ) ε f ∧
      ∀ x, f x ≠ 0 → IsRegularSemisimple (projection σ x)}
    zero_mem' := ⟨fun a x => (mul_zero _).symm, fun x h => (h rfl).elim⟩
    add_mem' := ?_
    smul_mem' := ?_ }
  · intro f g hf hg
    constructor
    · intro a x
      change f _ + g _ = _ * (f x + g x)
      rw [hf.1, hg.1, mul_add]
    · intro x hx
      by_cases h : f x = 0
      · exact hg.2 x (fun he => hx (show f x + g x = 0 by rw [he, h, add_zero]))
      exact hf.2 x h
  · intro c f hf
    constructor
    · intro a x
      change c * f _ = _ * (c * f x)
      rw [hf.1, mul_left_comm]
    · intro x hx
      exact hf.2 x (fun he => hx (show c * f x = 0 by rw [he, mul_zero]))

/-- A closed joint image suffices for exact interpolation. This also applies
when only the image of the regular tests is finite dimensional. -/
theorem kpRegularInterpolation_of_closed {ι : Type*} :
    letI := D.topology
    ∀ (T : ι → Distribution E),
    IsClosed (↑((kpRegularTestSpace σ D ε).map (LinearMap.pi T)) : Set (ι → ℂ)) →
    ∀ f : SchwartzBruhat E, IsAntiGenuine (inl σ) ε f →
      (∀ i, Tendsto (fun m => T i (kpRegularTraceCutoff σ D m f)) atTop (𝓝 (T i f))) →
      ∃ g ∈ kpRegularTestSpace σ D ε, ∀ i, T i g = T i f := by
  let := D.topology
  intro T hc f hf ht
  have hlim : Tendsto (fun m => LinearMap.pi T (kpRegularTraceCutoff σ D m f))
      atTop (𝓝 (LinearMap.pi T f)) := tendsto_pi_nhds.mpr ht
  obtain ⟨g, hg, he⟩ := hc.mem_of_tendsto hlim (Eventually.of_forall fun m =>
    ⟨_, ⟨kpRegularTraceCutoff_antiGenuine σ D m ε f hf,
      kpRegularTraceCutoff_regular σ D m f⟩, rfl⟩)
  exact ⟨g, hg, congrFun he⟩

theorem kpRegularInterpolation {ι : Type*} [Finite ι] :
    letI := D.topology
    ∀ (T : ι → Distribution E) (f : SchwartzBruhat E), IsAntiGenuine (inl σ) ε f →
      (∀ i, Tendsto (fun m => T i (kpRegularTraceCutoff σ D m f)) atTop (𝓝 (T i f))) →
      ∃ g ∈ kpRegularTestSpace σ D ε, ∀ i, T i g = T i f := by
  let := D.topology
  intro T
  have hclosed (S : Submodule ℂ (ι → ℂ)) : IsClosed (S : Set (ι → ℂ)) := by
    let := Fintype.ofFinite ι
    exact S.closed_of_finiteDimensional
  exact kpRegularInterpolation_of_closed σ D ε T (hclosed _)

variable [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hr hψ in
/-- One regular anti-genuine replacement works simultaneously for the given
finite family of irreducible admissible representations. -/
theorem kpRegularInterpolation_character {ι : Type*} [Finite ι] :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure]
      {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (τ : ∀ i, Representation ℂ σ.Extension (V i)) (ht : ∀ i, IsAdmissible (τ i)),
      (∀ i, (τ i).IsIrreducible) →
      ∀ f : SchwartzBruhat σ.Extension, IsAntiGenuine (inl σ) ε f →
      ∃ g ∈ kpRegularTestSpace σ D ε, ∀ i,
        Character.distribution μ (τ i) (ht i) g = Character.distribution μ (τ i) (ht i) f := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ V _ _ τ ht hir f hf
  exact kpRegularInterpolation σ D ε (fun i => Character.distribution μ (τ i) (ht i)) f hf
    (fun i => kpRegularTraceCutoff_character hζ hH hr hψ D (τ i) (ht i) (hir i) μ f)

end Langlands.KazhdanPatterson

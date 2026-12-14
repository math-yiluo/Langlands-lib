import Langlands.Covering.KazhdanPatterson.KPRegularFibre

/-! # Simultaneous regular replacement for characters of finite local span -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology HarmonicAnalysis HarmonicAnalysis.Distribution
open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup

open Classical
open NormalizedTwoCocycle.Extension (projection inl)
/-- The span seen by tests supported in `U`. -/
def kpLocalTraceSpan {E ι : Type*} [TopologicalSpace E] (U : Set E) (χ : ι → Distribution E) :=
  Submodule.span ℂ (Set.range fun i => (χ i).comp (SchwartzBruhat.supportedIn U).subtype)

private theorem closed_image.{u} {E : Type u} {ι : Type*} [TopologicalSpace E] (U : Set E)
    (χ : ι → Distribution E) (h : FiniteDimensional ℂ (kpLocalTraceSpan U χ))
    (R : Submodule ℂ (SchwartzBruhat E)) :
    IsClosed (↑((R ⊓ SchwartzBruhat.supportedIn U).map (LinearMap.pi χ)) : Set (ι → ℂ)) := by
  let S := kpLocalTraceSpan U χ
  let φ (i : ι) : S := ⟨(χ i).comp (SchwartzBruhat.supportedIn U).subtype,
    Submodule.subset_span (Set.mem_range_self i)⟩
  let A : Module.Dual ℂ S →ₗ[ℂ] (ι → ℂ) :=
    LinearMap.pi fun i => Module.Dual.eval ℂ S (φ i)
  have hle : (R ⊓ SchwartzBruhat.supportedIn U).map (LinearMap.pi χ) ≤ LinearMap.range A := by
    rintro _ ⟨g, ⟨_, hg⟩, rfl⟩
    exact ⟨(Module.Dual.eval ℂ (SchwartzBruhat.supportedIn U) ⟨g, hg⟩).comp S.subtype, rfl⟩
  have hcl (W : Submodule ℂ (ι → ℂ)) [FiniteDimensional ℂ W] : IsClosed (W : Set (ι → ℂ)) :=
    W.closed_of_finiteDimensional
  have hr (M : Type u) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (B : Module.Dual ℂ M →ₗ[ℂ] (ι → ℂ)) : FiniteDimensional ℂ (LinearMap.range B) := by
    infer_instance
  have hS : FiniteDimensional ℂ S := h
  have := hr S A
  have := Submodule.finiteDimensional_of_le hle
  exact hcl _

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (ε : rootsOfUnity n F →* ℂˣ)

/-- The replacement can be chosen with no enlargement of support. -/
theorem kpRegularInterpolation_of_finiteSpan {ι : Type*} :
    letI := D.topology
    ∀ (χ : ι → Distribution σ.Extension) (f : SchwartzBruhat σ.Extension),
      IsAntiGenuine (inl σ) ε f → FiniteDimensional ℂ (kpLocalTraceSpan (Function.support f) χ) →
      (∀ i, Tendsto (fun m => χ i (kpRegularTraceCutoff σ D m f)) atTop (𝓝 (χ i f))) →
      ∃ g ∈ kpRegularTestSpace σ D ε ⊓ SchwartzBruhat.supportedIn (Function.support f),
        ∀ i, χ i g = χ i f := by
  let := D.topology
  intro χ f hf hfin ht
  have hc := closed_image _ χ hfin (kpRegularTestSpace σ D ε)
  have hlim : Tendsto (fun m => LinearMap.pi χ (kpRegularTraceCutoff σ D m f))
      atTop (𝓝 (LinearMap.pi χ f)) := tendsto_pi_nhds.mpr ht
  obtain ⟨g, hg, he⟩ := hc.mem_of_tendsto hlim (Eventually.of_forall fun m => by
    refine ⟨_, ⟨⟨kpRegularTraceCutoff_antiGenuine σ D m ε f hf,
      kpRegularTraceCutoff_regular σ D m f⟩, ?_⟩, rfl⟩
    intro x hx
    unfold kpRegularTraceCutoff at hx
    rw [SchwartzBruhat.cutoff_apply, Set.indicator_of_mem
      (Set.mem_of_indicator_ne_zero hx)] at hx
    exact hx)
  exact ⟨g, hg, congrFun he⟩

end Local

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

variable {ι : Type*} (V : Finset (Global.FinitePlace K))
  (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "L" => fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion
set_option hygiene false in
local notation "T" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c hc ρ
set_option hygiene false in
local notation "G" => fun v : V => (T v).Extension
set_option hygiene false in
local notation "η" => fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val ε hε).val

include hcoeff
/-- Only the restricted characters at active indices need span a finite-dimensional space. -/
theorem kpFibre_hasSum_of_finiteSpan :
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    haveI : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (χ : ∀ v, Option ι → Distribution (G v)), (∀ v x, KPCharacterOrZero (μ v) (χ v x)) →
      ∀ (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ),
      (∀ g : ∀ v, SchwartzBruhat (G v), (∀ v, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) →
        HasSum (fun i => kpFibreTerm χ d t a g (some i)) (kpFibreTerm χ d t a g none)) →
      ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (inl (T v)) (η v) (f v)) →
      (∀ v, FiniteDimensional ℂ (kpLocalTraceSpan (Function.support (f v))
        (fun x : {x : Option ι | d x = t ∧ a x ≠ 0} => χ v x.val))) →
        HasSum (fun i => kpFibreTerm χ d t a f (some i)) (kpFibreTerm χ d t a f none) := by
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ hχ d t a hreg f hf hfin
  let S := {x : Option ι | d x = t ∧ a x ≠ 0}
  choose g hg he using fun v => kpRegularInterpolation_of_finiteSpan (T v) (D v) (η v)
    (fun x : S => χ v x.val) (f v) (hf v) (hfin v) (fun x =>
      KPCharacterOrZero.tendsto hcoeff (D v) (μ v) _ (hχ v x.val) (f v))
  have hfg : kpFibreTerm χ d t a f = kpFibreTerm χ d t a g := by
    funext x
    unfold kpFibreTerm
    by_cases ha : a x = 0
    · simp [ha]
    split
    · rename_i hx
      exact congrArg (· * a x) (Finset.prod_congr rfl fun v _ => (he v ⟨x, hx, ha⟩).symm)
    · rfl
  rw [hfg]
  exact hreg g (fun v => (hg v).1)

end Langlands.KazhdanPatterson

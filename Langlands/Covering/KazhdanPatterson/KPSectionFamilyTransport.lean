import Langlands.Covering.KazhdanPatterson.KPSectionTestFamily
import Langlands.Covering.KazhdanPatterson.KPTraceLevelConvolution

/-! # Varying a transported test at one finite place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
namespace Langlands.KazhdanPatterson.KPArchRadial
open HarmonicAnalysis HarmonicAnalysis.Distribution Hecke.TestFunction Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {X : Type*}
section Transport
variable {G Y : Type*} [Group G] [Group Y] [TopologicalSpace G] [TopologicalSpace Y]
  (e : G ≃ₜ* Y) (f : X → SchwartzBruhat G)

/-- Carry each test forward by a topological group isomorphism. -/
def sectionTransport (x : X) : SchwartzBruhat Y := pullback e.symm.toHomeomorph (f x)

theorem sectionTransport_apply (x : X) (y : Y) :
    sectionTransport e f x y = f x (e.symm y) := rfl

theorem sectionTransport_level (h : ∀ᶠ k in 𝓝 (1 : G), ∀ x g, f x (g*k) = f x g) :
    ∀ᶠ k in 𝓝 (1 : Y), ∀ x y, sectionTransport e f x (y*k) = sectionTransport e f x y := by
  have he : Tendsto e.symm (𝓝 1) (𝓝 1) := by
    have h1 : Continuous (fun y => e.symm y) := e.symm.continuous
    simpa only [map_one] using h1.tendsto 1
  filter_upwards [he.eventually h] with k hk x y
  rw [sectionTransport_apply,sectionTransport_apply,map_mul,hk]

theorem sectionTransport_anti {A B : Type*} [Group A] [Group B] (j : A →* G) (j' : B →* Y)
    (χ : A →* ℂˣ) (χ' : B →* ℂˣ) (a : B → A)
    (hj : ∀ b, e (j (a b)) = j' b) (hc : ∀ b, χ (a b) = χ' b)
    (h : ∀ x, IsAntiGenuine j χ (f x)) (x : X) : IsAntiGenuine j' χ' (sectionTransport e f x) := by
  intro b y
  rw [sectionTransport_apply,sectionTransport_apply,map_mul,← hj,e.symm_apply_apply,h x,hc]

end Transport

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r
variable {A : Type} [CommGroup A] (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  [∀ w, IsTopologicalGroup (D.localCocycle w).Extension]
local notation "E" => fun w => (D.localCocycle w).Extension

/-- Assume a fixed tensor off one finite place and common right invariance
there. The resulting two finite tensors have common compact open right levels
and every member has compact support. -/
theorem finiteTensor_levels [Finite A]
    (ho : ∀ᶠ w in cofinite, IsOpen (D.liftedLevel w : Set ((E) w)))
    (hp : ∀ w, IsLocalHomeomorph (projection (D.localCocycle w)))
    {ε : A →* ℂˣ} {f : X → ∀ w : V, (L) w → ℂ} {u : X → ∀ w : V, (E) w → ℂ}
    (ht : ∀ x, kpTraceTensorFactors D ε (f x) (u x)) (x₀ : X) (v : W)
    (hf : ∀ i : W, i ≠ v → ∀ x, f x (.inl i) = f x₀ (.inl i))
    (hu : ∀ i : W, i ≠ v → ∀ x, u x (.inl i) = u x₀ (.inl i))
    (hl : ∀ i : W, IsLocallyConstant (f x₀ (.inl i)))
    (ht' : ∀ i : W, IsLocallyConstant (u x₀ (.inl i)))
    (hfv : ∀ᶠ k in 𝓝 (1 : (L) (.inl v)), ∀ x g, f x (.inl v) (g*k) = f x (.inl v) g)
    (huv : ∀ᶠ k in 𝓝 (1 : (E) (.inl v)), ∀ x g, u x (.inl v) (g*k) = u x (.inl v) g) :
    letI := D.adelicTopology
    let l := fun x => finiteLinearTensor (fun i : W => f x (.inl i))
    let t := fun x => finiteCoverTensor D ε⁻¹ (fun i : W => u x (.inl i))
    HasCommonRightLevel l ∧ (∀ x, HasCompactSupport (l x)) ∧
    HasCommonRightLevel t ∧ (∀ x, HasCompactSupport (t x)) := by
  let := D.adelicTopology
  refine ⟨finiteLinearTensor_level (n := n) ?_,fun x => finiteLinearTensor_compact (n := n)
    (f x) (ht x).2.1 (ht x).2.2.1,finiteCoverTensor_level D ho hp (u := u)
    (fun x => (ht x).2.2.2.1) ?_,fun x => finiteCoverTensor_compact D ho hp
    (ht x).2.2.2.1 (ht x).2.2.2.2.2.1 (ht x).2.2.2.2.2.2⟩
  · refine HasLocalRightLevels.of_single v x₀ hf hl (fun i => (ht x₀).2.1 _) ?_ hfv
    filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually (ht x₀).2.2.1] with i hi k hk g
    rw [hi,hi,(J (.inl i)).mul_mem_cancel_right hk]
  · refine HasLocalRightLevels.of_single v x₀ hu ht' (fun i => (ht x₀).2.2.2.2.2.1 _) ?_ huv
    filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually ((ht x₀).levelUnit D)] with i hi k hk g
    exact hi.right g k hk

end Langlands.KazhdanPatterson.KPArchRadial

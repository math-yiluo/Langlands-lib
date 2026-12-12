import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatCompositionHolomorphy
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningRegularCocycle

/-! Continuation of the normalized flat-value identity on the common strip. -/

noncomputable section

open Filter MeasureTheory NumberField Set TopologicalSpace Topology
open scoped Classical Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Analysis.Meromorphic
open NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω₀ ω₁ : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {μ : @Measure (Adeles K) (borel (Adeles K))}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)

private abbrev sourceStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

private abbrev commonStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) (b : Equiv.Perm (Fin r)) :
    Set (Fin r → ℂ) := sourceStrip n l ∩ kpWeylParameter b ⁻¹' sourceStrip n (fun i => l (b⁻¹ i))

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω₀) (hl : IsKPEisensteinExponent D c ω₀ l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω₀ i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

include hOpen hπ hA hσ

/-- A normalized flat-value identity on a neighborhood of one parameter in the
common strip determines the cocycle throughout that strip. -/
def KPNormalizedFlatCocycleIdentityTheoremStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a b : W), IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K b)) ω₀ ω₁ →
    ∀ {f : E → ℂ}, f ∈ S ω₀ → ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
    (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S ω₁) →
    ∀ {ν₀ : V}, ν₀ ∈ commonStrip n l b →
    (fun η => N (a * b) (F η)) =ᶠ[𝓝 ν₀] (fun η => N a (N b (F η))) →
    ∀ {ν : V}, ν ∈ commonStrip n l b →
      KPNormalizedFlatValueCocycleAt (hOpen := hOpen) (hπ := hπ) (hA := hA) (hσ := hσ)
        N a b ω₁ (F ν) ν

set_option maxHeartbeats 800000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.flatValueCocycleAt_of_eventuallyEq :
    KPNormalizedFlatCocycleIdentityTheoremStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω₀ := ω₀) (ω₁ := ω₁) (N := N) (l := l) := by
  intro a b hω₁ f hf F hF hsec ν₀ hν₀ heq ν hν
  refine ⟨⟨kpNormalizedFlatSection D N b F ν, hsec ν hν.1,
    flatBorelFamily_kpNormalizedFlatSection b F ν⟩, ?_⟩
  have hCommon : IsOpen (commonStrip n l b) :=
    (isOpen_strip n l).inter ((isOpen_strip n _).preimage (kpWeylParameterHomeomorph b).continuous)
  let Wb : V →ₗ[ℝ] V :=
    { toFun := kpWeylParameter b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hConvex : Convex ℝ (commonStrip n l b) :=
    (convex_strip n l).inter ((convex_strip n _).linear_preimage Wb)
  let L : ℂ →ₗ[ℝ] V := (LinearMap.toSpanSingleton ℂ V (ν - ν₀)).restrictScalars ℝ
  let γ (z : ℂ) := ν₀ + z • (ν - ν₀)
  have hγ : Differentiable ℂ γ :=
    (differentiable_id.smul_const (ν - ν₀)).const_add ν₀
  have hγ₀ : γ 0 = ν₀ := by simp [γ]
  have hγ₁ : γ 1 = ν := by
    change ν₀ + (1 : ℂ) • (ν - ν₀) = ν
    rw [one_smul, add_comm, sub_add_cancel]
  let U := γ ⁻¹' commonStrip n l b
  have hU : IsOpen U := hCommon.preimage hγ.continuous
  have hUc : Convex ℝ U := (hConvex.translate_preimage_right ν₀).linear_preimage L
  have h₀ : (0 : ℂ) ∈ U := by simpa only [U, mem_preimage, hγ₀] using hν₀
  have h₁ : (1 : ℂ) ∈ U := by simpa only [U, mem_preimage, hγ₁] using hν
  have htend : Tendsto γ (𝓝 0) (𝓝 ν₀) := by
    rw [← hγ₀]
    exact hγ.continuous.continuousAt
  funext g
  have hleft : DifferentiableOn ℂ (fun z => N (a * b) (F (γ z)) g) U :=
    (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ (a * b) hf hF g).comp
      hγ.differentiableOn (fun z hz => (show γ z ∈ commonStrip n l b from hz).1)
  have hright := hN.differentiableOn_flatComposition hμ hω hl hχ hχinv hΛ a b hω₁ hf hF hsec
    g hU hγ.differentiableOn (fun _ hz => hz)
  have hnear : (fun z => N (a * b) (F (γ z)) g) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => N a (N b (F (γ z))) g) :=
    (htend.eventually heq).mono fun _ hz => congrFun hz g
  have hone := eqOn_of_isPreconnected_of_eventuallyEq hleft hright hU hUc.isPreconnected h₀ hnear h₁
  simpa only [hγ₁] using hone

end Langlands.KazhdanPatterson

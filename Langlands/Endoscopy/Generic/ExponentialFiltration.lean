import Langlands.Endoscopy.Generic.TwistedFiltration
import Langlands.Endoscopy.Generic.TwistedDuality
import Langlands.Endoscopy.Generic.ExponentialCoordinates
import Langlands.Endoscopy.Generic.ExponentialBounds
import Langlands.Endoscopy.Generic.ChartContraction

/-! # Twisted compact tests from a split exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered NormedSpace
open scoped Pointwise _root_.Topology
universe g h w o k

/-- A compatible exponential realization, bracket pairings, torus bounds and
Whittaker character formula construct the two filtrations for twisted comparison.
The analytic push, local measure normalization and orbit patch are inputs. -/
def ExponentialFiltrationStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {X Y T : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
    [IsUltrametricDist X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [ProperSpace Y] [IsModuleTopology F (X × Y)]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    {N : Type w} [NormedRing N] [NormedAlgebra F N] [CompleteSpace N] [IsUltrametricDist N]
    (θ : MulAut G) (ι : H →* G) (e : OpenPartialHomeomorph ((X × Y) × T) G)
    (f : OpenPartialHomeomorph T H) (i : ((X × Y) × T) →L[F] N) (ρ : G →* N)
    (b : (X × Y) × T →+ (X × Y) × T →+ (X × Y) × T) (b' : T →+ T →+ T)
    (ψ : UnitaryAdditiveCharacter F) (z : T)
    {γ : LinearMap.BilinForm F (X × Y)} (hs : γ.IsSymm) (hn : γ.Nondegenerate)
    {β : LinearMap.BilinForm F T} (hs' : β.IsSymm) (hn' : β.Nondegenerate)
    (β₀ : LinearMap.BilinForm F ((X × Y) × T))
    (d : (X × Y) →ₗ[F] (X × Y)) (d' : T →ₗ[F] T) (q : T →L[F] T)
    (U Q : Subgroup G) (χ : U →* ℂˣ) (a : Fˣ →* G)
    (D : Fˣ → ((X × Y) × T) →L[F] ((X × Y) × T)) (C : ℝ) (l : ℕ),
    let p := fun y : (X × Y) × T => ((y.1.1,(0 : Y)),q y.2)
    let hβ := isSelfDualBicharacter_pairingCharacter ψ hs' hn'
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    let r := Real.sqrt (m ^ l) / Real.sqrt δ
    Continuous θ → Function.Involutive θ → Function.Injective ι → Continuous ι →
    (∀ h, θ (ι h) = ι h) → Topology.IsEmbedding i → Function.Injective ρ →
    0 ∈ e.source → (∀ y ∈ e.source, ρ (e y) = exp (i y)) →
    (∀ᶠ y in 𝓝 (0 : (X × Y) × T), θ (e y) = e (-y.1,y.2)) →
    0 ∈ f.source → (∀ v ∈ f.source, (0,v) ∈ e.source ∧ ι (f v) = e (0,v)) →
    (∀ y w, i (b y w) = i y * i w - i w * i y) →
    (∀ v w, b (0,v) (0,w) = (0,b' v w)) →
    (∀ y, β₀ (0,z) y = β z y.2) → (∀ v w, β (d' v) w = β z (b' v w)) →
    (∀ y w, β₀ (0,z) (b y w) = γ (d y.1) w.1 + β (d' y.2) w.2) →
    (∀ v w, γ (d v) w = -γ (d w) v) → (∀ v w : X × Y, γ (d (v.1,0)) w = γ (d v) (0,w.2)) →
    (∀ v, q (q v) = q v) → (∀ v w, β (d' v) w = -β (d' w) v) →
    (∀ v w, β (d' (q v)) w = β (d' v) (w - q w)) →
    (∀ v, d v = 0 → v.1 = 0) → (∀ v, d' v = 0 → q v = 0) →
    (∀ v, q v = 0 → β z v = 0) → Module.finrank F Y = Module.finrank F X + l →
    IsClosed (U : Set G) → IsClosed (Q : Set G) → IsLocallyConstant χ →
    (∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u) → (∀ y ∈ Q, θ y ∈ Q) →
    (∀ t, θ (a t) = a t) → 0 < C →
    (∀ (t : Fˣ) y, y ∈ e.source → D t y ∈ e.source → e (D t y) = a t * e y * (a t)⁻¹) →
    (∀ᶠ y in 𝓝 (0 : (X × Y) × T), ∀ t : Fˣ,
      let g := a t * e y * (a t)⁻¹
      (g ∈ U ↔ p y = y) ∧ (g ∈ Q ↔ p y = 0) ∧
      ∀ u : U, g = u.val → (χ u)⁻¹ = inversePhase ψ β₀ (0,z) t y) →
    (∀ t : Fˣ, ‖(t : F)‖ ≤ 1 → ∀ y,
      (p y = y → ‖D t⁻¹ y‖ ≤ ‖(t : F)‖ ^ 2 * (C * ‖y‖)) ∧
      (p y = 0 → ‖D t y‖ ≤ C * ‖y‖)) →
    (∀ s : Fˣ, ‖(s : F)‖ < 1 → ∀ u : U,
      Tendsto (fun n : ℕ => (a (s ^ n))⁻¹ * u.val * a (s ^ n)) atTop (𝓝 1)) →
    ∃ (Z : AddSubgroup T) (s : Fˣ),
      let t := fun n : ℕ => s ^ n
      IsOpen (Z : Set T) ∧ IsCompact (Z : Set T) ∧ ‖(s : F)‖ < 1 ∧
      Tendsto (fun n => (t n : F)) atTop (𝓝 0) ∧
      (∀ c : Fˣ, ∀ v, d' v ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) c ↔
        v ∈ scaledSubgroup Z c ⊔ (LinearMap.ker d').toAddSubgroup) ∧
      ∀ (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ν : Measure H)
        [ν.IsHaarMeasure] [ν.IsMulRightInvariant] (V : Set H)
        (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
        (u : SchwartzBruhat G) [MulAction H T] (dT : AdditiveHaarMeasure T)
        {O : Type o} [Fintype O] (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
        IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → V ∈ 𝓝 (1 : H) →
        IsOpen V → (∀ j h : H, j * h * j⁻¹ ∈ V ↔ h ∈ V) → f.target ⊆ V →
        Distribution.ofMeasure μ u = 1 →
        (∀ᶠ n in atTop, ν.real (f '' (scaledSubgroup Z (t n) : Set T)) =
          dT.measure.real (scaledSubgroup Z (t n) : Set T)) →
        (∀ j, SquareHomogeneous F (Γ.regular j) Γ.dim) →
        (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) →
        (∀ j, j ≠ r₀ → z ∉ (Γ.regular j).support) → (∀ j, z ∉ (Γ.lower j).support) →
        OrbitPatch H z (Γ.regular r₀) Γ.dim (fun n => dilationRadius (t n))
          (fun n => {y : T | y - z ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) (t n)}) →
        ∃ B : ℕ → CompactType μ, CompactType.Approximates B U χ ∧ CompactType.Stable B ∧
          (∀ᶠ n in atTop, (B n).Invariant θ) ∧ 0 < r ∧
          IsolatesCompact Γ (pairingFourierSB ψ hs' hn' dT) (tensorLift f P u) θ B r₀ r

end Langlands.Endoscopy.Generic

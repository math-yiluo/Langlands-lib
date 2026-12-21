import Langlands.Endoscopy.Generic.FactoredPush
import Langlands.Endoscopy.Generic.LatticeQuotient
import Langlands.Endoscopy.Tempered.WhittakerFiltrationStatement
import Langlands.Endoscopy.Generic.TwistedIsolation

/-! # A stable family of compact tests for twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Filter Tempered
open scoped Pointwise _root_.Topology Asymptotics
universe g h w o k

/-- Paired coordinates at large levels and a fixed-group orbit patch give the
compact approximation, stability, invariance and isolation used in twisted descent. -/
def TwistedFiltrationStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F]
    [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {X Y T : Type} [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
    [IsUltrametricDist X] [ProperSpace X]
    [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    [IsUltrametricDist Y] [ProperSpace Y]
    [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    [IsUltrametricDist T] [ProperSpace T] [IsModuleTopology F T] [MeasurableSpace T] [BorelSpace T]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ν : Measure H) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant]
    (θ : MulAut G) (ι : H →* G) (V : Set H)
    (P : SchwartzBruhat G →ₗ[ℂ] SchwartzBruhat H →ₗ[ℂ] SchwartzBruhat G)
    (e : OpenPartialHomeomorph ((X × Y) × T) G) (f : OpenPartialHomeomorph T H)
    (A : AddSubgroup X) (B : AddSubgroup Y) (Z : AddSubgroup T) (t : ℕ → Fˣ) (d : ℕ)
    {N : Type w} [NormedRing N] (ρ : G →* N) (W : Set ((X × Y) × T))
    (U Q : Subgroup G) (χ : U →* ℂˣ) (K : ℕ → OpenSubgroup G)
    (u : SchwartzBruhat G) (ψ : UnitaryAdditiveCharacter F) [MulAction H T]
    {β : LinearMap.BilinForm F T} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dT : AdditiveHaarMeasure T) {O : Type o} [Fintype O]
    (Γ : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O) (z : T),
    let hβ := isSelfDualBicharacter_pairingCharacter ψ hs hn
    let L := (A.prod B).prod Z
    let D := (AddMonoidHom.id (X × Y) + AddMonoidHom.id (X × Y)).prodMap (AddMonoidHom.id T)
    let m := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ)
    let δ := m ^ Module.finrank F (X × Y)
    let r := Real.sqrt (m ^ d) / Real.sqrt δ
    IsTwistedPush μ ν θ ι V P → TwistedFibers ν θ ι V δ P → V ∈ 𝓝 (1 : H) →
    Continuous θ → Function.Involutive θ → Function.Injective ι → (∀ h, θ (ι h) = ι h) →
    ChartAddition F e → (∀ᶠ p in 𝓝 (0 : (X × Y) × T), θ (e p) = e (-p.1,p.2)) →
    0 ∈ f.source → (∀ᶠ z in 𝓝 (0 : T), ι (f z) = e (0,z)) →
    IsCompact (A : Set X) → IsOpen (A : Set X) → IsCompact (B : Set Y) → IsOpen (B : Set Y) →
    IsCompact (Z : Set T) → IsOpen (Z : Set T) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    Module.finrank F Y = Module.finrank F X + d → W ∈ 𝓝 (0 : (X × Y) × T) →
    (fun v => v) =O[𝓝 0] (fun v => ρ (e v) - 1) →
    (fun v => ρ (e v) - 1) =O[𝓝 0] (fun v => v) →
    IsClosed (U : Set G) → IsClosed (Q : Set G) → IsLocallyConstant χ →
    (∀ u : U, ∃ v : U, v.val = θ u ∧ χ v = χ u) → (∀ q ∈ Q, θ q ∈ Q) →
    Continuous ι → IsOpen V → (∀ j m : H, j * m * j⁻¹ ∈ V ↔ m ∈ V) → f.target ⊆ V →
    Distribution.ofMeasure μ u = 1 →
    (∀ i, SquareHomogeneous F (Γ.regular i) Γ.dim) →
    (∀ j, SquareHomogeneous F (Γ.lower j) (Γ.lowerDim j)) →
    (∀ i, i ≠ r₀ → z ∉ (Γ.regular i).support) → (∀ j, z ∉ (Γ.lower j).support) →
    OrbitPatch H z (Γ.regular r₀) Γ.dim (fun n => dilationRadius (t n))
      (fun n => {y : T | y - z ∈ scaledSubgroup (hβ.annihilator (Z : Set T)) (t n)}) →
    (∀ y : U, ∀ᶠ n in atTop, y.val ∈ K n) →
    (∀ J : OpenSubgroup G, ∀ᶠ n in atTop, ∀ y : Q, y.val ∈ K n → y.val ∈ J) →
    (∀ᶠ n in atTop,
      let Bₙ := scaledSubgroup (L.map D) (t n)
      let Zₙ := scaledSubgroup Z (t n)
      (∀ y : U, y.val ∈ K n → y.val ∈ K (n+1)) ∧
      (∀ y : Q, y.val ∈ K (n+1) → y.val ∈ K n) ∧
      ∃ (a : G) (M R I : AddSubgroup ((X × Y) × T))
        (b : (X × Y) × T →+ (X × Y) × T →+ (X × Y) × T) (α : AddChar ((X × Y) × T) ℂˣ)
        (q : (X × Y) × T →+ (X × Y) × T)
        (U' Q' : Subgroup H) (χ' : U' →* ℂˣ) (K' : OpenSubgroup H)
        (M' R' I' : AddSubgroup T) (b' : T →+ T →+ T),
        let x := MulAut.conj a
        θ a = a ∧ WhittakerCoordinates U χ Q (K n) a e Bₙ M R I b α ∧
        (∀ v ∈ W, α ((t n : F) ^ 2 • v) = 1) ∧
        (∀ y ∈ A, x (e (t n • ((y,0),0))) ∈ U) ∧ (∀ y ∈ B, x (e (t n • ((0,y),0))) ∈ Q) ∧
        (∀ v ∈ Bₙ, q v ∈ Bₙ) ∧ (∀ v ∈ R, q v = 0) ∧
        (∀ v ∈ t n • (L : Set ((X × Y) × T)), x (e v) ∈ U → q v = v) ∧
        (∀ y : U, y.val ∈ K (n+1) → ∃ v ∈ M, q v = v ∧ y.val = x (e v)) ∧
        IsClosed (U' : Set H) ∧ IsClosed (Q' : Set H) ∧ IsLocallyConstant χ' ∧
        WhittakerCoordinates U' χ' Q' K' 1 f Zₙ M' R' I' b' (inversePhase ψ β z (t n)) ∧
        (∀ y : U', ∃ v : U, v.val = x (ι y) ∧ χ v = χ' y) ∧ (∀ j ∈ Q', x (ι j) ∈ Q) ∧
        ν.real (K' : Set H) = dT.measure.real (Zₙ : Set T)) →
    ∃ C : ℕ → CompactType μ, (∀ᶠ n in atTop, (C n).K = K n) ∧
      CompactType.Approximates C U χ ∧ CompactType.Stable C ∧
      (∀ᶠ n in atTop, (C n).Invariant θ) ∧ 0 < r ∧
      IsolatesCompact Γ (pairingFourierSB ψ hs hn dT) (tensorLift f P u) θ C r₀ r

end Langlands.Endoscopy.Generic

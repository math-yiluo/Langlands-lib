import Langlands.Endoscopy.Tempered.OrdinaryCoefficientStatement
import Langlands.Endoscopy.Tempered.BracketPhaseStatement

/-! # Whittaker types from factorizations and bracket coordinates -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter MeasureTheory

universe g f y

/-- Chart data before extending the Whittaker character to the compact group.
The deep comparison uses only the positive factor of a product. -/
structure WhittakerCoordinates {G : Type g} [Group G] [TopologicalSpace G]
    (U : Subgroup G) (χ : U →* ℂˣ) (P : Subgroup G) (K : OpenSubgroup G) (a : G)
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph Y G) (L M Z J : AddSubgroup Y)
    (b : Y →+ Y →+ Y) (α : AddChar Y ℂˣ) : Prop where
  compactGroup : IsCompact (K : Set G)
  factor : ∀ k : K, ∃ (u : U) (p : P), u.val ∈ K ∧ p.val ∈ K ∧ k.val = u.val * p.val
  isOpen : IsOpen (L : Set Y)
  compact : IsCompact (M : Set Y)
  half : ∀ x ∈ L, ∃ m ∈ M, m + m = x
  skew : ∀ x y, b x y = -b y x
  dual : ∀ m, (∀ x ∈ L, α (b m x) = 1) ↔ m ∈ L ⊔ Z
  error : ∀ x ∈ J, α x = 1
  inverse : ∀ m ∈ M, e (-m) = (e m)⁻¹
  image : ∀ g : G, a * g * a⁻¹ ∈ K ↔ g ∈ e '' (L : Set Y)
  deep : ∀ x ∈ L, (∃ l ∈ L, x - (l + l) ∈ Z) →
    ∀ (u : U) (p : P), u.val ∈ K → p.val ∈ K → u.val * p.val = a * e x * a⁻¹ →
      (χ u)⁻¹ = α x
  linearize : ∀ m ∈ M, ∀ x ∈ L, ∃ y ∈ L, ∃ v ∈ L,
    e y = e m * e x * (e m)⁻¹ ∧ e v = e y * (e x)⁻¹ ∧
    (∃ l ∈ L, v - (l + l) ∈ Z) ∧ y - (b m x + x) ∈ J ∧ v - b m x ∈ J

/-- The character of the negative Fourier center on a lattice at scale `t`. -/
def inversePhase {F : Type f} [Field F] [TopologicalSpace F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] (β : LinearMap.BilinForm F Y)
    (x : Y) (t : Fˣ) : AddChar Y ℂˣ :=
  Circle.toUnits.compAddChar
    (ψ.toAddChar.compAddMonoidHom (β (-((t ^ 2)⁻¹ • x))).toAddMonoidHom)

/-- A filtration with opposite factors, a regular orbit patch and bracket
control of the next positive factor supplies stable approximating types and
the conjugation phases in `WhittakerLattices`. -/
def WhittakerFiltrationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) (P : Subgroup G) (K : ℕ → OpenSubgroup G)
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [MulAction G Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y) (e : OpenPartialHomeomorph Y G)
    (x : Y) (D : Distribution Y) (d : ℕ) (L : AddSubgroup Y) (t : ℕ → Fˣ),
    let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
    IsClosed (U : Set G) → IsClosed (P : Set G) → IsLocallyConstant χ →
    IsOpen (L : Set Y) → IsCompact (L : Set Y) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    OrbitPatch G x D d (fun n => dilationRadius (t n))
      (fun n => {y : Y | y - x ∈ scaledSubgroup (hB.annihilator (L : Set Y)) (t n)}) →
    (∀ u : U, ∀ᶠ n in atTop, u.val ∈ K n) →
    (∀ H : OpenSubgroup G, ∀ᶠ n in atTop, ∀ p : P, p.val ∈ K n → p.val ∈ H) →
    (∀ᶠ n in atTop,
      let Lₙ := scaledSubgroup L (t n)
      (∀ u : U, u.val ∈ K n → u.val ∈ K (n+1)) ∧
      (∀ p : P, p.val ∈ K (n+1) → p.val ∈ K n) ∧
      μ.real (K n : Set G) = dY.measure.real (Lₙ : Set Y) ∧
      ∃ (a : G) (M Z J : AddSubgroup Y) (b : Y →+ Y →+ Y) (q : Y →+ Y),
        WhittakerCoordinates U χ P (K n) a e Lₙ M Z J b (inversePhase ψ β x (t n)) ∧
        (∀ l ∈ Lₙ, q l ∈ Lₙ) ∧ (∀ z ∈ Z, q z = 0) ∧
        ∀ u : U, u.val ∈ K (n+1) → ∃ m ∈ M, q m = m ∧ u.val = a * e m * a⁻¹) →
    WhittakerLattices.{g,y,f,y} μ U χ ψ hs hn dY e x D d

end Langlands.Endoscopy.Tempered

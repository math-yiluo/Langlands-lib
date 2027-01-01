import Langlands.Endoscopy.Generic.GermGeometry

/-! # Whittaker tests from filtrations in a second chart -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker MulAction

universe g h i v o k r

/-- The output common to the ordinary classical filtrations. The test lattice is
polar for the tangent map, and its Whittaker construction works for every
orbital distribution with a unit patch on the corresponding dual cells. -/
def PolarFiltration {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (V : Subgroup H) (ξ : V →* ℂˣ)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F) {Z : Type} [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F Z] [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z]
    [MulAction H Z] (β : LinearMap.BilinForm F Z) (dZ : AdditiveHaarMeasure Z)
    (e : OpenPartialHomeomorph Z H) (x : Z) (d : Module.End F Z) : Prop :=
  ∃ (hs : β.IsSymm) (hn : β.Nondegenerate) (P : AddSubgroup Z) (s : ℕ → Fˣ),
    let B := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator (P : Set Z)
    IsOpen (P : Set Z) ∧ IsCompact (P : Set Z) ∧
    (∀ t : Fˣ, ∀ y, d y ∈ scaledSubgroup B t ↔
      y ∈ scaledSubgroup P t ⊔ (LinearMap.ker d).toAddSubgroup) ∧
    Tendsto (fun n => (s n : F)) atTop (𝓝 0) ∧
    ∀ (R : Distribution Z) (m : ℕ),
      (∃ W ∈ 𝓝 (0 : Z), ∀ J ⊆ W, IsOpen J → IsCompact J →
        ∀ h : H, ν.real ((fun z => h * e z * h⁻¹) '' J) = dZ.measure.real J) →
      OrbitPatch H x R m (fun n => dilationRadius (s n))
        (fun n => {z | z - x ∈ scaledSubgroup B (s n)}) →
      WhittakerLattices.{h,0,0,r} ν V ξ ψ hs hn dZ e x R m

/-- Use the finite orbit fiber and the normalized patches of an expansion to
apply a Whittaker filtration in another chart. -/
def GermFiltrationStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    {m : ℕ} (f : A.Y → Fin m → F) (a : O) (U : Subgroup G) (χ : U →* ℂˣ)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (V : Subgroup H) (ξ : V →* ℂˣ) {Z : Type} [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F Z] [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z]
    [BorelSpace Z] [MulAction H Z] [ContinuousSMul H Z]
    (β : LinearMap.BilinForm F Z) (dZ : AdditiveHaarMeasure Z) (e : OpenPartialHomeomorph Z H)
    (b : G ≃ₜ* H) (L : A.Y ≃L[F] Z) (d : Module.End F Z) (R : Distribution Z),
    let x := L (A.x a)
    A.OrbitFiber f → μ.map b = ν → A.dY.measure.map L = dZ.measure →
    (∀ g, b g ∈ V ↔ g ∈ U) → (∀ (u : U) (v : V), b u = v → χ u = ξ v) →
    (∀ g : G, ∀ y, L (g • y) = b g • L y) → (∀ y z, A.β y z = β (L y) (L z)) →
    (∀ᶠ y in 𝓝 (0 : A.Y), b (A.e y) = e (L y)) →
    (∀ φ, R φ = A.D.regular a (Hecke.TestFunction.pullback L.toHomeomorph φ)) →
    (∃ W ∈ 𝓝 (0 : Z), ∀ J ⊆ W, IsOpen J → IsCompact J →
      ∀ h : H, ν.real ((fun z => h * e z * h⁻¹) '' J) = dZ.measure.real J) →
    (∀ (M : AddSubgroup A.Y) (P : AddSubgroup Z) (s : ℕ → Fˣ),
      (∀ y, L y ∈ P ↔ y ∈ M) → IsOpen (P : Set Z) → IsCompact (P : Set Z) →
      (∀ y, (∀ z ∈ P, ψ.complex (β z (d y)) = 1) ↔
        y ∈ P ⊔ (LinearMap.ker d).toAddSubgroup) →
      (∃ u : Z → H, u x = 1 ∧ ContinuousAt u x ∧
        ∀ᶠ z in 𝓝 x, z ∈ orbit H x → u z • x = z) →
      Tendsto (fun n => (s n : F)) atTop (𝓝 0) →
      OrbitPatch G (A.x a) (A.D.regular a) A.D.dim (fun n => dilationRadius (s n))
        (fun n => {y | y - A.x a ∈ scaledSubgroup
          ((isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg).annihilator (M : Set A.Y))
          (s n)})) →
    PolarFiltration.{h,r} ν V ξ ψ β dZ e x d →
    WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a) (A.D.regular a) A.D.dim ∧
    ∀ [μ.Regular] [μ.IsMulRightInvariant],
      (∀ j, ∀ Ω ℓ : functionals U χ (π.rep j), Ω.val ≠ 0 → ∃ c : ℂ, ℓ = c • Ω) →
      ∀ j, A.D.coeff j a = indicator (Nontrivial (functionals U χ (π.rep j)))

end Langlands.Endoscopy.Tempered

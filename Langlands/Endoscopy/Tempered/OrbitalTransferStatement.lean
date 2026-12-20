import Langlands.Endoscopy.Tempered.CosetTransferStatement
import Langlands.Endoscopy.Tempered.RegularRayStatement
import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! Orbital hypotheses for the transfer of regular germ coefficients. -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter

universe g h i j o p k l r

/-- A continuous invariant map cuts out the nilpotent cone. The orbit
distributions used in the expansion have the indicated square homogeneities. -/
def CharacterGerm.InvariantFiber {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type g} [Group G] [TopologicalSpace G]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MulAction G Y] [ContinuousSMul G Y]
    {I : Type i} {O : Type o} (D : CharacterGerm.{i,0,o,k} I Y O)
    {b : ℕ} (χ : Y → Fin b → F) : Prop :=
  letI := t2Space_of_finiteDimensional F Y
  Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧ D.FiniteCone G (χ ⁻¹' {χ 0}) ∧
  (∀ a, SquareHomogeneous F (D.regular a) D.dim) ∧
  (∀ j, SquareHomogeneous F (D.lower j) (D.lowerDim j))

/-- A common square dilation of one pair of rows can be read off from
other matching equations, allowing a common scalar on each pair. -/
def CommonRay {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [MulAction G Y]
    {Z : Type} [AddCommGroup Z] [Module F Z] [TopologicalSpace Z]
    [IsModuleTopology F Z] [MulAction H Z]
    {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)
    (d d' : ℕ) (q₀ : R) (s : Fˣ) : Prop :=
  ∀ᶠ n in atTop, ∃ (q : R) (c : ℂ),
    (A q₀).ray d s n = c • (A q).value ∧ (B q₀).ray d' s n = c • (B q).value

/-- The four matching conditions for normalized square dilations, from
finite coset calculations, local comparison of group and Lie algebra
orbits, and a common ray with regular slices. -/
def OrbitalTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [LocallyCompactSpace H] [SigmaCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {Z : Type} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    [TopologicalSpace Z] [IsModuleTopology F Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction H Z] [ContinuousSMul H Z] [SMulCommClass H F Z]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)
    {β' : LinearMap.BilinForm F Z} (hs' : β'.IsSymm) (hn' : β'.Nondegenerate)
    (dZ : AdditiveHaarMeasure Z) {I : Type i} {J : Type j}
    {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (D : CharacterGerm.{i,0,o,k} I Y O) (D' : CharacterGerm.{j,0,p,l} J Z P)
    (Δ : O → ℂ) {R : Type r} (A : R → OrbitRow μ Y) (B : R → OrbitRow ν Z)
    (e : OpenPartialHomeomorph Y G) (e' : OpenPartialHomeomorph Z H)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop) (rank : ℕ)
    {b b' : ℕ} (χ : Y → Fin b → F) (χ' : Z → Fin b' → F) (q₀ : R) (s : Fˣ),
    letI := IsModuleTopology.isTopologicalAddGroup F Y
    letI := IsModuleTopology.isTopologicalAddGroup F Z
    let γ := fourierTransferFactor ψ β β'
    CosetVolumes A B →
    CosetIntegrals A B dY.measure (isSelfDualBicharacter_pairingCharacter ψ hs hn)
      dZ.measure (isSelfDualBicharacter_pairingCharacter ψ hs' hn') γ →
    Module.finrank F Y = D.dim + rank → Module.finrank F Z = D'.dim + rank →
    OrbitalNeighborhoods A B F e e' D.dim D'.dim M →
    D.InvariantFiber (G := G) χ → D'.InvariantFiber (G := H) χ' →
    Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius s‖ < 1 →
    CommonRay A B D.dim D'.dim q₀ s →
    (A q₀).RegularSlices D s Δ → (B q₀).RegularSlices D' s (fun _ => 1) →
    ∀ (t : ℕ → Fˣ) (C : ℕ → SchwartzBruhat Y → SchwartzBruhat G)
      (C' : ℕ → SchwartzBruhat Z → SchwartzBruhat H),
    ((∀ φ, ∀ᶠ n in atTop, InChart e (regularDilation D.dim (t n) φ) (C n φ)) ∧
      ∀ φ, ∀ U ∈ 𝓝 (1 : G), ∀ᶠ n in atTop, Function.support (C n φ) ⊆ U) →
    ((∀ φ, ∀ᶠ n in atTop, InChart e' (regularDilation D'.dim (t n) φ) (C' n φ)) ∧
      ∀ φ, ∀ V ∈ 𝓝 (1 : H), ∀ᶠ n in atTop, Function.support (C' n φ) ⊆ V) →
    Transfers (D.onCharts (pairingFourierSB ψ hs hn dY) (fun n => dilationRadius (t n)) C)
      (D'.onCharts (pairingFourierSB ψ hs' hn' dZ) (fun n => dilationRadius (t n)) C')
      M (LieMatches A B) γ Δ

end Langlands.Endoscopy.Tempered

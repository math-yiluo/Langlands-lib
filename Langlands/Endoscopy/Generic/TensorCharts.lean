import Langlands.Endoscopy.Generic.TensorSlices

/-! # Group orbital equations on a product chart -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Filter

universe g h k n

/-- The local matching criterion using group classes in the individual
factors. Target tests are sums of tensors with support in the chosen
neighborhoods. -/
def FactorNeighborhoods {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {Y Z P : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup P] [Module F P]
    [MulAction G Y] [MulAction H Z] [MulAction K P]
    {Q : Type n} (X : Q → OrbitRow μ Y) (A : Q → OrbitRow ν Z) (B : Q → OrbitRow ρ P)
    (e : OpenPartialHomeomorph Y G) (a : OpenPartialHomeomorph Z H) (b : OpenPartialHomeomorph P K)
    (d r s : ℕ) (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop) : Prop :=
  ∃ U ∈ 𝓝 (1 : G), ∃ V ∈ 𝓝 (1 : H), ∃ W ∈ 𝓝 (1 : K),
    ∀ (t : Fˣ) (f : SchwartzBruhat G) (m : ℕ) (u : Fin m → SchwartzBruhat H)
      (v : Fin m → SchwartzBruhat K),
    Function.support f ⊆ U → (∀ i, Function.support (u i) ⊆ V) →
    (∀ i, Function.support (v i) ⊆ W) →
    (∀ q (c : (X q).Classes) (p : (A q).Classes) (p' : (B q).Classes),
      (∀ i, (c i).InChartAt e d t) → (∀ i, (p i).InChartAt a r t) →
      (∀ i, (p' i).InChartAt b s t) →
      (X q).groupValue c f = ∑ i, (A q).groupValue p (u i) * (B q).groupValue p' (v i)) →
    M f (∑ i, SchwartzBruhat.tensor (u i) (v i))

/-- Promote the chart criterion on individual factors to product matching. -/
def TensorChartsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K] {ρ : Measure K}
    {Y Z P : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [AddCommGroup P] [Module F P]
    [T2Space Z] [T2Space P] [IsModuleTopology F Z] [IsModuleTopology F P]
    [MulAction G Y] [MulAction H Z] [MulAction K P] [MulAction (H × K) (Z × P)]
    {Q : Type n} (X : Q → OrbitRow μ Y) (A : Q → OrbitRow ν Z) (B : Q → OrbitRow ρ P)
    (T : Q → OrbitRow (ν.prod ρ) (Z × P))
    (e : OpenPartialHomeomorph Y G) (a : OpenPartialHomeomorph Z H) (b : OpenPartialHomeomorph P K)
    (d r s : ℕ) (M : SchwartzBruhat G → SchwartzBruhat (H × K) → Prop),
    1 ∈ a.target → 1 ∈ b.target →
    (∀ (g : H × K) (x : Z × P), g • x = (g.1 • x.1, g.2 • x.2)) →
    (∀ q, TensorRow (A q) (B q) (T q)) →
    (∀ q, (T q).value = Distribution.tensor (A q).value (B q).value) →
    FactorNeighborhoods (F := F) X A B e a b d r s M →
    OrbitalNeighborhoods X T F e (a.prod b) d (r+s) M

end Langlands.Endoscopy.Generic

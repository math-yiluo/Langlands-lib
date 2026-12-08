import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedRefinementReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedSingletonHolomorphy

/-!
# Tempered holomorphy from refinement over ℂ

The complex discrete-series blocks are tempered character blocks. The singleton theorem
therefore supplies the closed-cone result for their families. Zero-twist product
presentations then allow the pointwise refinement theorem to handle arbitrary tempered
blocks over `ℂ`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape

/-- The complex case of MW §I.1 (2), restricted to irreducible admissible discrete-series
blocks. -/
def ComplexDiscreteSeriesHolomorphy : Prop :=
  TemperedHolomorphyForBlocks ℂ complexParameterSystem
    (fun n (b : Block ℂ n) => ∃ t, IsDiscreteSeriesBlock complexParameterSystem b t)

/-- The complex normalized cocycle implies holomorphy and nonvanishing on the closed
inversion cone for irreducible admissible complex discrete-series blocks. -/
theorem complexDiscreteSeriesHolomorphy_of_cocycle
    (hcoc : NormalizedCocycleFor ℂ complexParameterSystem) :
    ComplexDiscreteSeriesHolomorphy := by
  intro a N B π hπ
  choose t x hparam hdisc _ using fun i => (hπ i).2
  have hB : B = singletons N :=
    eq_singletons_of_size_one fun i => ((hparam i).1).symm
  subst B
  refine complexTemperedSingletonHolomorphyFor_of_cocycle hcoc a N π
    (fun i => ⟨(hπ i).1, [x i], hparam i, ?_⟩)
  intro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact hdisc i

/-- The complex case of MW §I.1 (2) follows from the complex normalized cocycle and
pointwise compatibility of normalized intertwining with induction in stages. -/
theorem complexTemperedHolomorphyFor_of_cocycle_of_refinedIntertwining
    (hcoc : NormalizedCocycleFor ℂ complexParameterSystem)
    (href : RefinedIntertwiningAtPointFor ℂ complexParameterSystem) :
    TemperedHolomorphyFor ℂ complexParameterSystem :=
  temperedHolomorphyFor_of_refinedIntertwining complexParameterSystem
    (fun n (b : Block ℂ n) => ∃ t, IsDiscreteSeriesBlock complexParameterSystem b t)
    href complex_tempered_discrete_product (complexDiscreteSeriesHolomorphy_of_cocycle hcoc)

end Langlands.NormalizedIntertwining.Archimedean

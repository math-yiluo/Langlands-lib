import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCuspidalStatement

/-! # Nonvanishing of continued Jacquet functionals for discrete series inducing data -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive

universe u v b

/-- For a cuspidal parabolic pair and a generic irreducible unitary discrete
series of the zero Levi, a family of Whittaker functionals continuing the
Jacquet integrals in the sense of `EntireJacquet` is nonzero at every
exponent. -/
def CuspidalJacquetNonvanishing : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Module.Dual ℂ σ.Space)
    (Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)),
    GenericCell B P c χ → P.IsCuspidal → σ.IsUnitary → P.zeroLevi.IsIrreducibleDiscreteSeries σ →
    SmoothWhittaker c χ σ ω → EntireJacquet c χ σ ω Ω → ∀ x, Ω x ≠ 0

end Langlands.Endoscopy.GenericIntertwining.SmoothModel

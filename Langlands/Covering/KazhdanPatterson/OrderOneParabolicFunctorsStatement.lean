import Langlands.Covering.KazhdanPatterson.OrderOneCover
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.AllFieldBZ.Representation.Induction.Parabolic
import Langlands.AllFieldBZ.Representation.Jacquet.Parabolic
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Comparison of the normalized parabolic functors in degree one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ)) (B : BlockShape r)

/-- In degree one, restriction of projection identifies the covered Levi
with the ordinary ordered product of the linear blocks. -/
def orderOneLeviEquiv :
    letI := D.topology
    leviPreimage B σ ≃ₜ* B.Levi F :=
  letI := D.topology
  (QuotientIntegration.subgroupContinuousMulEquiv (orderOneCoverEquiv σ D)
    (leviPreimage B σ) (B.leviSubgroup F) (fun _ => Iff.rfl)).trans (B.leviEquivContinuous F).symm

/-- Transport a genuine smooth representation of the degree-one covered Levi
to the product of the linear blocks. -/
def orderOneLeviToLinear (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)) :
    KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B ⥤ SmoothRep.{0, u, v} ℂ (B.Levi F) :=
  letI := D.topology
  (genuineSmoothProperty (leviCoefficientInclusion σ B) ε).ι ⋙
    SmoothRep.pullbackFunctor (orderOneLeviEquiv σ D B).symm

/-- The two normalized functor comparisons for one degree-one cover and block
shape. The ordinary functors use the ambient local-field instances. -/
def OrderOneParabolicFunctorComparison (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)) :
    Prop :=
  let F₀ := AllFieldBZ.LocalFieldPackage.ofField F
  let T : F₀.TopologicalData := LocalFieldData.ofInstances F
  let hn : ((1 : ℕ) : F) ≠ 0 := by simp
  Nonempty
    (kpNormalizedInduction.{v, u} σ D hn ε B ⋙ orderOneToLinear σ D ε ≅
      orderOneLeviToLinear σ D B ε ⋙ T.normalizedParabolicInductionFunctor B) ∧
  Nonempty
    (kpNormalizedJacquet.{v, u} σ D hn ε B ⋙ orderOneLeviToLinear σ D B ε ≅
      orderOneToLinear σ D ε ⋙ T.normalizedJacquetFunctor B)

/-- In degree one, normalized induction and normalized Jacquet restriction
for every block shape agree with the corresponding ordinary functors over the
same nonarchimedean local field, via the projection transports. -/
def OrderOneParabolicFunctorsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)) (B : BlockShape r),
    OrderOneParabolicFunctorComparison.{u, v} σ D B ε

end Langlands.KazhdanPatterson

import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.MaximalUnramifiedBuildingData

/-! # The coefficient towers for tame descent over the maximal unramified fields -/

noncomputable section

universe u

open scoped ValuativeRel
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- A finite tame Galois extension of ramification index `e` induces a cyclic Galois
extension of degree `e` on the maximal unramified fields. The two normalized orders
compare with factor `e`, and the corresponding integer extension is finite projective. -/
def TameLiftedFieldsStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
    IsValuationExtension F l →
    ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
    let K := ↥(inertiaFixedField F)
    let L := ↥(inertiaFixedField l)
    let A := ↥(fixedFieldIntegers F)
    let S := ↥(fixedFieldIntegers l)
    ∃ (_ : Algebra F L) (_ : IsScalarTower F l L) (_ : Algebra K L),
    letI : Module K L := Algebra.toModule
    letI : SMul K L := Algebra.toSMul
    ∃ (_ : IsScalarTower F K L) (_ : FiniteDimensional K L) (_ : IsGalois K L)
      (_ : IsCyclic (L ≃ₐ[K] L)) (_ : Algebra A S) (_ : Algebra A L)
      (_ : IsScalarTower A K L) (_ : IsScalarTower A S L)
      (_ : Module.Finite A S) (_ : Module.Projective A S),
      Module.finrank K L = e ∧
        ∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
            (Units.map (algebraMap K L).toMonoidHom a) =
          (e : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a

end Langlands.Geometry.Building

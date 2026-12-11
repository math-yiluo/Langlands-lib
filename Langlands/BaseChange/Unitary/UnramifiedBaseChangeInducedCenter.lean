import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Induced centres after unramified base change -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- After a finite unramified extension inside a separable closure, a rational Borel model of
the base change of a group with induced centre again has induced centre. -/
def UnramifiedBaseChangeInducedCenter (M : RationalBorelModel k B) : Prop :=
  M.HasInducedCenter →
    ∀ (E : IntermediateField k (SeparableClosure k)), FiniteDimensional k E →
      ArithmeticUnramified k E →
      ∀ [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
        (GE : Type u) [Group GE] [TopologicalSpace GE] (BE : BorelData GE)
        (ME : RationalBorelModel E BE),
        (∃ e : (GroupScheme.baseChange (algebraBaseMap k E)).obj M.group ≅ ME.group,
          ∃ b : (GroupScheme.baseChange (algebraBaseMap k E)).obj M.borel ≅ ME.borel,
            (GroupScheme.baseChange (algebraBaseMap k E)).map M.borelMap ≫ e.hom =
              b.hom ≫ ME.borelMap) →
        ME.HasInducedCenter

end Langlands.BaseChange.Unitary.PrincipalSeries

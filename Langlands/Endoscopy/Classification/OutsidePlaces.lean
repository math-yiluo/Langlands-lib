import Langlands.Endoscopy.Classification.OutsideRamification

/-! # Common good places on the base field -/

noncomputable section
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global PacketTable PacketTable.SimpleLifts
universe u v w i g r o e

namespace PacketTable.SimpleLifts.FiniteData
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places} (P : FiniteData T)

/-- Test the field, characters and localized labels above a base place,
including both components at split places. -/
def GoodAbove (v₀ : FinitePlace P.base.F) : Prop :=
  ∀ p : FinitePlace D.E, p.asIdeal.LiesOver v₀.asIdeal →
    p ≠ D.place ∧ p ∉ Set.range T.place ∧ Algebra.IsUnramifiedAt (𝓞 P.base.F) p.asIdeal ∧
    P.center.determinant.IsUnramifiedAt p ∧ (∀ j, (P.center.omega j).IsUnramifiedAt p) ∧
    (∀ hu : x.G.kind = .unitary,
      (P.mok hu).ambient.χ.IsUnramifiedAt p ∧
      ∀ j, ((P.mok hu).simple j).χ.IsUnramifiedAt p ∧
        ((P.mok hu).primary j).χ.IsUnramifiedAt p) ∧
    ∀ h k, let A := P.away p h k
            ∃ I : Subgroup A.Y, A.localData.ab '' (I : Set A.Y) =
              {a : (p.adicCompletion D.E)ˣ | ValuativeRel.valuation _ (a : p.adicCompletion D.E) = 1} ∧
              A.SphericalBlocks I ∧ (∀ hu : x.G.kind = .unitary, I = (P.unitary hu p h k).inertia)

end PacketTable.SimpleLifts.FiniteData

/-- Starting with any finite level, the additional places to vary can be
chosen disjoint from the distinguished and auxiliary places. -/
def OutsidePlacesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places} (P : FiniteData T)
    (S₀ : Finset (FinitePlace P.base.F)),
    ∃ S : Finset (FinitePlace P.base.F),
      (∀ v ∈ S, v ≠ P.base.u₀ ∧ v ∉ Set.range P.base.v) ∧
      ∀ v, v ≠ P.base.u₀ → v ∉ Set.range P.base.v → v ∉ S → v ∉ S₀ ∧ P.GoodAbove v

end Langlands.Endoscopy.Classification

import Langlands.Endoscopy.Classification.LateFinite

/-! # Ramification in the complementary finite factors -/

noncomputable section
open scoped Classical NumberField
namespace Langlands.Endoscopy.Classification
open Langlands.Global PacketTable PacketTable.SimpleLifts Parameter Parameter.GlobalGL
  Parameter.LocalKind Real.ArthurPlace

universe u v w i g r o e

namespace PacketTable.SimpleLifts.Away
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {C : D.Central} {p : FinitePlace D.E}
    (A : Away C p)

/-- Trivial inertia and Deligne action for the GL labels, retaining the Arthur lengths. -/
def SphericalBlocks (I : Subgroup A.Y) : Prop :=
  ∀ b ∈ localize A.f D.blocks.sum,
    ∃ r : LRep nonarchimedean A.Y b.m, lClassOf r = b.label ∧
      (∀ t ∈ I, lWeil r.val t = 1) ∧ (∀ d, r.val (deligneIn nonarchimedean A.Y d) = 1)

variable {A}

/-- Count the individual diagonal entries of a single generic parent. -/
def Ordinary.entriesAt (R : A.Ordinary) (j : (B.P x).I) :=
  expand R.entries (localize A.f {D.genericEntry j})

/-- The exceptional entry records the entire restriction to units of its parent. -/
def Ordinary.Exceptional (R : A.Ordinary) (j : (B.P x).I)
    (χ : HarmonicAnalysis.Quasicharacter (p.adicCompletion D.E)) : Prop :=
  R.exception = some j ∧ Tame χ ∧ (x.G.kind = .oddSO → Even (B.factorLength x j).val) ∧
  ∀ a : (p.adicCompletion D.E)ˣ, ValuativeRel.valuation _ (a : p.adicCompletion D.E) = 1 →
    χ a = (C.omega j).finiteComponent p a ∧ χ a ^ 2 = 1 ∧
    C.determinant.finiteComponent p a = χ a ^ (B.factorLength x j).val

end PacketTable.SimpleLifts.Away

/-- A common finite exceptional set determined before choosing complementary place data. -/
def OutsideRamificationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (C : D.Central),
    (x.G.kind ≠ .unitary → ∃ S : Finset (FinitePlace D.E),
      (∀ p, p ∈ S ↔ ∃ j, ¬ (C.omega j).IsUnramifiedAt p) ∧
      ∀ p (A : Away C p) (R : A.Ordinary),
        (∀ j, (¬ (C.omega j).IsUnramifiedAt p ↔ ∃ χ ∈ R.entriesAt j, Ramified χ) ∧
          ∀ χ ∈ R.entriesAt j, Ramified χ → R.Exceptional j χ) ∧
        (p ∉ S → ∀ I : Subgroup A.Y,
          (∀ t ∈ I, ValuativeRel.valuation _ (A.localData.ab t : p.adicCompletion D.E) = 1) →
          A.SphericalBlocks I)) ∧
    ∀ p (A : Away C p) (U : A.Unitary), A.SphericalBlocks U.inertia

end Langlands.Endoscopy.Classification

import Langlands.CategoryTheory.AdjunctionLift
import Langlands.CategoryTheory.InductionMates

/-! # Normalizing both Jacquet comparisons at one induction comparison -/

open CategoryTheory

noncomputable section
namespace Langlands.CategoryTheory.DualityExchange

open AdjunctionLift

universe vC vM uC uM

section
variable {C : Type uC} {M : Type uM} [Category.{vC} C] [Category.{vM} M]
  {i i' : M ⥤ C} {r s r' s' : C ⥤ M}
  (a : i ⊣ r) (b : s ⊣ i) (a' : i' ⊣ r') (b' : s' ⊣ i')
  {D : Cᵒᵖ ⥤ C} {d : Mᵒᵖ ⥤ M} (φ : d ⋙ i ≅ i'.op ⋙ D)

/-- Both units and both counits are preserved after passing to the opposite
on the source. In each direction the source unit becomes the source counit. -/
def Exchanges (ρ : D ⋙ r ≅ s'.op ⋙ d) (σ : D ⋙ s ≅ r'.op ⋙ d) : Prop :=
  (UnitCompat a b'.op φ ρ ∧ CounitCompat a b'.op φ ρ) ∧
    (UnitCompat b a'.op σ φ ∧ CounitCompat b a'.op σ φ)

variable [D.IsEquivalence] [d.IsEquivalence]

/-- Transport for the first adjunction on the source and second on the target. -/
def firstToSecond : D ⋙ r ≅ s'.op ⋙ d := InductionMates.mates a b'.op φ

/-- Transport for the second adjunction on the source and first on the target. -/
def secondToFirst : D ⋙ s ≅ r'.op ⋙ d := (InductionMates.mates b a'.op).symm φ

end

/-- With induction fixed, arbitrary Jacquet comparisons admit unique corrections
making both exchanges hold. Normalization is natural under changes of the dualities
that preserve the induction comparison. -/
def NormalizationStatement : Prop :=
  ∀ {C : Type uC} {M : Type uM} [Category.{vC} C] [Category.{vM} M]
    {i i' : M ⥤ C} {r s r' s' : C ⥤ M}
    (a : i ⊣ r) (b : s ⊣ i) (a' : i' ⊣ r') (b' : s' ⊣ i')
    {D : Cᵒᵖ ⥤ C} {d : Mᵒᵖ ⥤ M} [D.IsEquivalence] [d.IsEquivalence]
    (φ : d ⋙ i ≅ i'.op ⋙ D) (ρ : D ⋙ r ≅ s'.op ⋙ d) (σ : D ⋙ s ≅ r'.op ⋙ d),
    let R := firstToSecond a b' φ
    let S := secondToFirst b a' φ
    Exchanges a b a' b' φ R S ∧
    ((UnitCompat a b'.op φ ρ ↔ ρ = R) ∧ (CounitCompat a b'.op φ ρ ↔ ρ = R)) ∧
    ((UnitCompat b a'.op σ φ ↔ σ = S) ∧ (CounitCompat b a'.op σ φ ↔ σ = S)) ∧
    (∀ (u : s'.op ⋙ d ≅ s'.op ⋙ d) (v : r'.op ⋙ d ≅ r'.op ⋙ d),
      Exchanges a b a' b' φ (ρ ≪≫ u) (σ ≪≫ v) ↔ u = ρ.symm ≪≫ R ∧ v = σ.symm ≪≫ S) ∧
    (∀ {E : Cᵒᵖ ⥤ C} {e : Mᵒᵖ ⥤ M} [E.IsEquivalence] [e.IsEquivalence]
      (θ : e ⋙ i ≅ i'.op ⋙ E) (α : d ≅ e) (β : D ≅ E),
      (∀ Y : Mᵒᵖ, φ.hom.app Y ≫ β.hom.app (i'.op.obj Y) = i.map (α.hom.app Y) ≫ θ.hom.app Y) →
      IsLift φ R θ (firstToSecond a b' θ) α β ∧
        IsLift S φ (secondToFirst b a' θ) θ β α)

end Langlands.CategoryTheory.DualityExchange

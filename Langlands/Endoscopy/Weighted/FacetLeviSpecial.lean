import Langlands.Endoscopy.Weighted.FacetLeviBase

/-! # Special positions under restriction to a rational Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

/-- A position that carries a special base for the ambient chart is special
for a rational Levi chart restricting it: the Levi has a maximal split torus
in its chart apartment, and every element of the torus normalizer acts on the
torus like a fixer in the Levi's reflection subgroup. -/
def LeviSpecialStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R T : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v₀ →
    ∀ {C : Chart R P} {L : Chart T P} {s : T ⊆ R} {l : L.G ⟶ C.G},
    C.Realizes t → C.NormalizedBy W → C.Restricts L s l →
    (∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (j : L.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup j ∧ j ≫ p = l) →
    Nonempty (C.Base v₀) → L.Special v₀

end Langlands.Endoscopy.Weighted.Facet

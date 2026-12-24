import Langlands.Endoscopy.Weighted.FacetLeviBase
import Langlands.Endoscopy.Weighted.LocalVerticesProof

/-! # Iwasawa covering at the special base point -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 120000

/-- The full compact of a special position gives the Iwasawa covering for
any rational parabolic with a Levi inherited in the chart. -/
def SpecialCoveringStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N → t.Position v₀ →
    ∀ {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G},
    C.Realizes t → C.NormalizedBy W → C.Restricts M h j →
    ∀ (b : C.Base v₀) (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (l : M.G ⟶ Q),
    IsParabolicSubgroup p → IsRationalLeviSubgroup l → l ≫ p = j →
      Set.range (rationalPoints.map p) * (b.model.integralPoints : Set (rationalPoints C.G)) = Set.univ

/-- Once the special compact gives the coverings, enumerate the parabolics
of a specified rational Levi for calculating its Arthur weight. -/
theorem Chart.Restricts.localParabolics (hcov : SpecialCoveringStatement.{i,x,y,r,u})
    {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ} {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) (hv : t.Position v₀)
    {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G}
    (ht : C.Realizes t) (hw : C.NormalizedBy W) (hm : C.Restricts M h j)
    (hj : ∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (l : M.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = j)
    (b : C.Base v₀) : Nonempty (LocalParabolics b.model j) :=
  (localVertices.{u,0} C.G M.G b.model j C.redG hj (hcov hp hr hv ht hw hm b)).1

end Langlands.Endoscopy.Weighted.Facet

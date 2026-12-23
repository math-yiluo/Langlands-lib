import Langlands.Endoscopy.Weighted.FacetModel
import Langlands.Endoscopy.Weighted.FacetFixed

/-! # Full compact reductions at positions with tame root values -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u u'

/-- Admissible positions are prime-integral on all the roots of any subsystem. -/
theorem Transport.Admissible.tame_roots {D : BasedDatum.{i,x,y}} {R S : Set D.I}
    {k : Type r} [Field k] {t : Transport R k} {v : ToralPoint D ℚ} {d : ℚ}
    (h : t.Admissible v d) (a : S) : ¬ ringChar k ∣ (v (D.datum.root a)).den :=
  h.2.1 (D.datum.root a)

/-- Full compact reductions and their grading at each fixed position whose
root values have denominators prime to the residue characteristic. -/
def TameCommonModelStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
    [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ}
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → E.NormalizedBy w → C.Realizes t → E.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    ∀ (f : C.Coordinates) (b : E.Coordinates), Nonempty (CommonModel f b t v)

/-- Specialize a comparison for all rational positions to tame root values. -/
theorem CommonModelStatement.tame (h : CommonModelStatement.{i,x,y,r,u,u'}) :
    TameCommonModelStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hc he ht ht' hv _
  exact h hp hr hc he ht ht' hv

end Langlands.Endoscopy.Weighted.Facet

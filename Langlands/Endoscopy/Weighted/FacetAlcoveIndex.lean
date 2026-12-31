import Langlands.Endoscopy.Weighted.FacetAlcoveIndexReduction
import Langlands.Endoscopy.Weighted.FacetFixerStepBoundProof
import Langlands.Endoscopy.Weighted.FacetCocharacterIndex

/-! # Directed indices of full pointwise alcove fixers -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u

/-- The two directed indices agree for every pair of regular positions. -/
theorem alcoveIndex : AlcoveIndexStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C t b N p q hc hN hr hb f hp hq
  exact hc.alcoveFixer_relIndex_of_bounds hN hr hb Iwahori.fixerStepBound
    Iwahori.cocharacterIndexBound f hp hq

theorem Chart.Realizes.alcoveFixer_relIndex
    {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {t : Transport R k} {b : Words W} {N : ℕ} {p q : ToralPoint D ℚ}
    (hc : C.Realizes t) (hN : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (f : C.Coordinates) (hp : t.Regular p) (hq : t.Regular q) :
    (C.alcoveFixer t q).relIndex (C.alcoveFixer t p) =
      (f.lattice q 0).relIndex (f.lattice p 0) :=
  alcoveIndex hc hN hr hb f hp hq

end Langlands.Endoscopy.Weighted.Facet

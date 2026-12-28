import Langlands.Endoscopy.Rigid.Global.RatioPush
import Langlands.Endoscopy.Rigid.Global.FiniteCup

namespace Langlands.Endoscopy.Rigid.Global

open NumberField Galois

universe u

/-- Compatibility of finite cups for ratio cocycles related by the dual
of the weighted map on places, up to a coboundary at the larger level. -/
def RatioTransitionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
    (i j : Index F) (h : i ≤ j) (hi : i.Admissible ι) (hj : j.Admissible ι)
    (a : i.RatioCocycle ι) (A : j.RatioCocycle ι) (t : j.level.Quot → i.PlaceRatios ι),
    (∀ (σ : Gal(AlgebraicClosure F/F)) (r : j.level.Quot),
      a.a (i.quotient σ) (quotMap h.1 r) * t (j.quotient σ * r) =
        t (j.quotient σ) * (σ • t r) * Index.pushRatios ι h (A.a (j.quotient σ) r)) →
    (A.finiteClass hj).down h = a.finiteClass hi

end Langlands.Endoscopy.Rigid.Global

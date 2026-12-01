import Langlands.AbelianScheme.PicardIdentityComponent
import Langlands.AbelianScheme.SemistableCurve

/-! # The identity component of the Picard functor of a semistable curve over a DVR -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The identity component `Pic⁰_{X/V}` of the Picard functor of a semistable curve over a
discrete valuation ring is a smooth, separated, quasi-compact commutative group scheme whose
fibres are the identity components of the Picard schemes of the fibres (Bosch, Lütkebohmert
and Raynaud, *Néron models*, §9.4, Theorem 1, after Deligne). Let `V` be a discrete
valuation ring and `x : X ⟶ Spec V` a semistable curve (`IsSemistableCurve x`). Then there
is a commutative group scheme `G` over `V` with smooth, separated and quasi-compact
structure morphism such that for every field `k`, every morphism `t : Spec k ⟶ Spec V` and
every pullback square formed by `j : Y ⟶ X`, `y : Y ⟶ Spec k`, `x` and `t`, the base change
of `G` along `t` is the identity component of the Picard scheme of `y`
(`IsPicardIdentityComponent y`). -/
def SemistablePicardZeroModelStatement : Prop :=
  ∀ (V : Type u) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (X : Scheme.{u}) (x : X ⟶ Spec (.of V)), IsSemistableCurve x →
      ∃ G : CommGroupScheme (Spec (.of V)),
        Smooth G.X.hom ∧ IsSeparated G.X.hom ∧ QuasiCompact G.X.hom ∧
          ∀ (k : Type u) [Field k] (t : Spec (.of k) ⟶ Spec (.of V)) (Y : Scheme.{u})
            (y : Y ⟶ Spec (.of k)) (j : Y ⟶ X), IsPullback j y x t →
              IsPicardIdentityComponent y ((CommGroupScheme.baseChange t).obj G)

end Langlands.AbelianScheme

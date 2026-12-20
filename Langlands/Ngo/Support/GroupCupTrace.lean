import Langlands.AbelianScheme.GroupScheme
import Langlands.Ngo.Support.CupTrace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # The smooth group trace and inversion in an exterior presentation -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Ngo.Counting

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- A basis of primitive generators yields a basis one degree below the top,
normalized so that integration against inverse pullback reads its singleton
coefficients in the original ordered monomial basis. -/
def GroupCupTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    [SmoothOfRelativeDimension d (toPoint G.X).left] (t : CupTateIso ℓ G.X d (2 * d))
    (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] (p q : Z ⟶ G.X),
    IsPullback p q (toPoint G.X) (toPoint G.X) →
    (∀ v : compactGroup ℓ G.X 1,
      let a := compactIncl ℓ G.X 1 v
      cupPullback ℓ (p * q) a = cupPullback ℓ p a + cupPullback ℓ q a) →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ G.X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ G.X) = cupScalar ℓ G.X →
    ∀ (e : ExteriorAlgebra (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ≃ₐ[PadicAlgCl ℓ] cupRing ℓ G.X),
      (∀ v, e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) = compactIncl ℓ G.X 1 v) →
    ∀ (I : Type v) [LinearOrder I] [Fintype I] (b : Module.Basis I (PadicAlgCl ℓ) (compactGroup ℓ G.X 1)),
      Fintype.card I = 2 * d →
      let B := b.ExteriorAlgebra.map e.toLinearEquiv
      let inv := cupPullback ℓ (𝟙 G.X)⁻¹
      let tr := cupTrace ℓ G.X d t
      tr (B Finset.univ) ≠ 0 ∧
      (∀ s, inv (B s) = (-1 : PadicAlgCl ℓ) ^ s.card • B s) ∧
      ∃ a : Module.Basis I (PadicAlgCl ℓ) (compactGroup ℓ G.X (2 * d - 1)),
        ∀ i x, let y := compactIncl ℓ G.X (2 * d - 1) (a i)
               tr (y * x) = -B.repr x {i} ∧ tr (y * inv x) = B.repr x {i}

end Langlands.Ngo.Support

import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.MultiplicationSpecialization

/-! # Curves on abelian varieties with geometrically connected preimages under multiplication -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Every abelian variety over an infinite field receives a smooth proper curve whose
preimages under multiplication by integers prime to the characteristic are geometrically
connected. For an infinite field `k` and an abelian variety `A` over `k`, there are a smooth
proper geometrically connected curve `c : C ⟶ Spec k` and a `k`-morphism `i : C ⟶ A` such
that, for every natural number `n` with `(n : k) ≠ 0`, the fibre product
`[n]⁻¹(C) = A ×_{[n], A, i} C` of multiplication by `n` and `i` is geometrically connected
over `k`. In Milne, *Jacobian varieties*, proof of Theorem 10.1, such a curve is a
nonsingular curve on `A` cut out by hyperplanes chosen with Bertini's theorem. Since `[n]` is
finite, étale and surjective, the ample-divisor argument of Lemma 10.3, applied to the
successive inverse images of these hyperplane sections, shows that `[n]⁻¹(C)` is geometrically
connected. -/
def ConnectedMultiplicationPreimageCurveStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (A : AbelianScheme (Spec (.of k))),
    ∃ (C : Scheme.{u}) (c : C ⟶ Spec (.of k)) (i : C ⟶ A.X.left),
      IsSmoothProperCurve c ∧ i ≫ A.X.hom = c ∧
        ∀ n : ℕ, (n : k) ≠ 0 →
          GeometricallyConnected (pullback.snd (hom (multiplication A n)) i ≫ c)

end Langlands.AbelianScheme

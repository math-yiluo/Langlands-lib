import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.FiniteOrderStableMaximalTorusProof

/-! # Proof: a stable torus through a fixed semisimple point -/

universe u

namespace Langlands.GroupScheme

/-- **A stable torus through a fixed semisimple point.** For a connected reductive group `G`
over an algebraically closed field of characteristic zero, an automorphism `α` of `G` of finite
order and an `α`-fixed `K`-point `s` in the image of a torus, some closed torus of `G` through
`s` is mapped into itself by `α`. Derived from R. Steinberg, *Endomorphisms of linear algebraic
groups*, Mem. Amer. Math. Soc. 80 (1968), Theorem 7.5, applied to the restriction of `α` to the
identity component of the centralizer of `s`. -/
theorem finiteOrderStableTorus : FiniteOrderStableTorusStatement.{u} :=
  FiniteOrderStableTorusReduction.finiteOrderStableTorus_of_stableMaximalTorus
    finiteOrderStableMaximalTorus

end Langlands.GroupScheme

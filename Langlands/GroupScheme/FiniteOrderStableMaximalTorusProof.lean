import Langlands.GroupScheme.FiniteOrderStableMaximalTorusReduction
import Langlands.GroupScheme.Absolute.AutomorphismStableBorelProof

/-! # Proof: a finite-order automorphism stabilizes a maximal torus -/

universe u

namespace Langlands.GroupScheme

/-- **A finite-order automorphism stabilizes a maximal torus** (R. Steinberg, *Endomorphisms of
linear algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), Theorem 7.5, maximal-torus part, for
automorphisms of finite order in characteristic zero). -/
theorem finiteOrderStableMaximalTorus : FiniteOrderStableMaximalTorusStatement.{u} :=
  finiteOrderStableMaximalTorus_of_automorphismStableBorel automorphismStableBorel

end Langlands.GroupScheme

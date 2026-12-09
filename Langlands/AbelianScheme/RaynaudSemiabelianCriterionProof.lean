import Langlands.AbelianScheme.RaynaudSemiabelianCriterionReduction
import Langlands.AbelianScheme.UnipotentInertiaSemiabelianReductionProof
import Langlands.AbelianScheme.AbelianInertiaQuasiUnipotentProof

/-! # Raynaud's criterion for semiabelian reduction

An abelian variety over the fraction field of a discrete valuation ring whose `n`-torsion is
rational, for an integer `n ≥ 3` invertible in the ring, has a Néron model with semiabelian
reduction (Silverberg and Zarhin, *Semistable reduction and torsion subgroups of abelian
varieties*, Ann. Inst. Fourier 45 (1995), Theorem 3.5; SGA 7 I, Exposé IX, Proposition 4.7).
The proof applies `raynaudSemiabelianCriterionReduction` to Grothendieck's Galois criterion and
to the quasi-unipotence of inertia. -/

universe u

namespace Langlands.AbelianScheme

/-- Raynaud's criterion: rational `n`-torsion for a unit `n ≥ 3` gives semiabelian reduction
(Silverberg and Zarhin 1995, Theorem 3.5; SGA 7 I, Exposé IX, Proposition 4.7). -/
theorem raynaudSemiabelianCriterion : RaynaudSemiabelianCriterionStatement.{u} :=
  raynaudSemiabelianCriterionReduction unipotentInertiaSemiabelianReduction
    abelianInertiaQuasiUnipotent

end Langlands.AbelianScheme

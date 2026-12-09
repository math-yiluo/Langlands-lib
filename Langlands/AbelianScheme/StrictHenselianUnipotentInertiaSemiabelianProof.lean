import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianJacobianReduction
import Langlands.AbelianScheme.JacobianQuotient
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof
import Langlands.AbelianScheme.JacobianPotentialSemiabelianProof
import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorProof

/-! # The Galois criterion for unipotent inertia over a strictly Henselian trait

Over a strictly Henselian discrete valuation ring, if the fundamental group of the generic point
acts unipotently on the rational `ℓ`-adic Tate module of an abelian variety, its Néron model
has semiabelian reduction (SGA 7 I, Exposé IX, Corollaire 3.8, (vi) ⇒ (i); Bosch,
Lütkebohmert and Raynaud, *Néron Models*, §7.4, Theorem 6). The proof applies
`strictHenselianUnipotentInertiaSemiabelianJacobianReduction` to Jacobian quotients,
quasi-sections of surjective homomorphisms, potential semiabelian reduction of Jacobians and the
descent of semiabelian reduction to an isogeny factor. -/

universe u

namespace Langlands.AbelianScheme

/-- Over a strictly Henselian discrete valuation ring, if inertia acts unipotently on the
rational `ℓ`-adic Tate module of an abelian variety over the fraction field, then its Néron
model has semiabelian reduction (SGA 7 I, Exposé IX, Corollaire 3.8, (vi) ⇒ (i)). -/
theorem strictHenselianUnipotentInertiaSemiabelian :
    StrictHenselianUnipotentInertiaSemiabelianStatement.{u} :=
  strictHenselianUnipotentInertiaSemiabelianJacobianReduction jacobianQuotient
    surjectiveHomQuasiSection jacobianPotentialSemiabelian
    strictHenselianUnipotentInertiaIsogenyFactor

end Langlands.AbelianScheme

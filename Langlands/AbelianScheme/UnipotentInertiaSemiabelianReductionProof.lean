import Langlands.AbelianScheme.UnipotentInertiaStrictHenselianReduction
import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianProof
import Langlands.AbelianScheme.NeronModelRamificationIndexOneBaseChange
import Langlands.CommutativeAlgebra.UnramifiedStrictHenselianDvrExtension

/-! # Semiabelian reduction from unipotent inertia

The direction from unipotent inertia to semiabelian reduction of Grothendieck's Galois
criterion over a discrete valuation ring (SGA 7 I, Exposé IX, Proposition 3.5 and
Corollaire 3.8, (vi) ⇒ (i), with the reduction 3.4.0 to a strictly Henselian trait). The proof
applies `unipotentInertiaStrictHenselianReduction` to the criterion over a strictly Henselian
discrete valuation ring, to Néron base change along extensions of ramification index one and to
the existence of unramified strictly Henselian extensions. -/

universe u

namespace Langlands.AbelianScheme

/-- Grothendieck's Galois criterion, from unipotent inertia to semiabelian reduction, over a
discrete valuation ring (SGA 7 I, Exposé IX, Proposition 3.5 and Corollaire 3.8,
(vi) ⇒ (i)). -/
theorem unipotentInertiaSemiabelianReduction :
    UnipotentInertiaSemiabelianReductionStatement.{u} :=
  unipotentInertiaStrictHenselianReduction strictHenselianUnipotentInertiaSemiabelian
    neronModelRamificationIndexOneBaseChange
    Langlands.CommutativeAlgebra.unramifiedStrictHenselianDvrExtension

end Langlands.AbelianScheme

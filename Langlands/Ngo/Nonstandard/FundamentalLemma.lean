import Langlands.Ngo.Nonstandard.LocalPair

/-! # The nonstandard fundamental lemma for Lie algebras -/

set_option autoImplicit false
open scoped ValuativeRel

namespace Langlands.Ngo
open Nonstandard

universe u v i j y z

attribute [local instance] LocalPair.field LocalPair.valuation LocalPair.topology LocalPair.localField
  LocalPair.baseField LocalPair.algebra LocalPair.group

/-- Ngô, Theorem 1.12.7. Compare the integral Lie tests on a paired disc
for all matching Haar measures on the regular semisimple centralizers. -/
def NonstandardStatement : Prop :=
  ∀ P : LocalPair.{u,v,i,j,y,z}, MatchedLieIntegrals P.ψ P.g P.h P.J P.K P.s P.t

end Langlands.Ngo

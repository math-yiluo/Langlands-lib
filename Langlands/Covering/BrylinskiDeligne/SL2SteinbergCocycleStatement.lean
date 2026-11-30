import Langlands.Covering.BrylinskiDeligne.SL2SteinbergFactor

/-!
# The SL₂ cocycle associated to a Steinberg cocycle

`SL2SteinbergCocycleStatement` asserts that the factor
`SteinbergCocycle.sl2Factor` built from a Steinberg cocycle on `Fˣ` satisfies
the two-cocycle identity on `SL(2, F)`, for trivial action on the coefficient
group. This is Corollary 5.12(a) of H. Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, Ann. Sci. ENS (4) 2 (1969),
printed p. 31 (`matsumoto-1969-sous-groupes-arithmetiques`), stated there over
an infinite field and here over every field. This file states the identity and
does not prove it.
-/

open scoped MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne

universe u v

/-- For a field `F`, a commutative group `A` and a Steinberg cocycle `c` on `Fˣ`
with values in `A`, Matsumoto's factor `c.sl2Factor` satisfies the two-cocycle
identity `z(g, h) z(gh, k) = z(g, hk) z(h, k)` on `SL(2, F)`. -/
def SL2SteinbergCocycleStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [CommGroup A]
    (c : SteinbergCocycle F A) (g h k : SL(2, F)),
    c.sl2Factor g h * c.sl2Factor (g * h) k =
      c.sl2Factor g (h * k) * c.sl2Factor h k

end Langlands.Covering.BrylinskiDeligne

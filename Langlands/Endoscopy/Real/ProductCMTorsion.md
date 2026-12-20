# Two ramified primes force the CM torsion group to consist of signs

`ProductGlobalization.CM.SecondPrime E p` records a second finite place of
the base of residue characteristic different from that of `p`, together
with a square root in `E` of a base element having odd order there. For a
quadratic CM extension of a totally real field, `Radical.torsion_eq_two`
combines this with `Radical E p` to prove that `NumberField.Units.torsionOrder E`
is two. This gives an arithmetic sufficient condition for the torsion
hypothesis in `CM.globalize`. The second place imposes no additional
component of the correcting character.

## Proof

First work with any `CM.Axis` in `E`. Every integral element `a` on which
conjugation acts by negation belongs to the selected prime. Indeed,
otherwise it is nonzero and has order zero. Dividing by the distinguished
anti-invariant axis element gives a fixed element of odd order, contrary
to the even order of the fixed diagonal ideles. This proves `Axis.anti_mem`.

For a torsion unit `ζ`, complex conjugation sends `ζ` to its inverse.
Their difference is integral and anti-invariant, so the square of `ζ`
reduces to one. If that square has prime order `l`, the sum of its first
`l` powers starting at exponent zero vanishes by the primitive root
identity. Reduction modulo the selected prime gives `l = 0` there, so
`l` is the residue characteristic.

Now suppose two axes have distinct residue characteristics. If the square
of a torsion unit were nontrivial, choose a prime divisor of its order and
raise the unit to the complementary factor. Its square now has that prime
order, forcing the two characteristics to coincide. Thus all squares are
one. A generator of the cyclic torsion group shows its order divides two,
and minus one gives the reverse divisibility. This proves `Axis.torsion_eq_two`.
Finally `Radical.axis` constructs both axes, and contraction to the rational
primes shows that their residue characteristics are distinct. The two
radicals can use the same radicand or different ones.

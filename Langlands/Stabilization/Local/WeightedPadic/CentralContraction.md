# Central contraction from twisted height

Let \(L\) be a source Levi with group \(M\) in \(G\). Suppose a
cocharacter \(\xi\) of a torus \(S\) maps under \(t:S\to M\) to a
central cocharacter fixed by the twist of \(M\). Write \(i\) for the
composite torus map to \(G\). Let \(m\) be a central rational point of
\(M\) fixed by that twist, \(k\) a positive integer and \(b\in F^\times\)
with \(|b|_F>1\). Assume that for every fixed rational character \(\chi\)
\[
  k H_M(m)(\chi)=\log |b|_F\,\langle t^*\chi,\xi\rangle .
\]
Then `central_contraction` identifies the rational points of the dynamic
unipotent group for \(i\circ\xi\) with the elements contracted by
conjugation by inverse powers of the image of \(m\).

## Fixed characters suffice

By `characterRestrict_periodic`, finite geometric outer order of an
automorphism implies a common positive period on rational characters.
Indeed, over the algebraic closure, iterated pullback is composition
with the iterated automorphism. An inner automorphism acts trivially
on every character. Equality of the character maps descends to the
base field.

`characterOrbitSum` adds the first \(n\) pullbacks of a character, starting
with the character itself. For a period \(n\) the sum is fixed by shifting
the indices. An invariant real additive functional evaluates on this
sum as \(n\) times its value on the original character. Thus if it
vanishes on fixed characters, it vanishes everywhere
(`eq_zero_of_fixedCharacters`). The local height of a fixed point is
invariant by functoriality of evaluation. Exponentiation now shows that
a fixed point of zero twisted height lies in the rational common norm
kernel (`mem_normKernel_of_fixedHeight`).

## Comparison of central points

`contractsBy_of_height_eq` applies this kernel criterion to the quotient
of two central fixed points of the same twisted height. The rational
center agrees with the rational points of the scheme center. Its
intersection with the common norm kernel is compact, as is its image in
the ambient group. The quotient therefore provides a commuting factor
in a compact subgroup, which preserves contraction by `ContractsBy.mul_iff`.

Finally, `chamberPoint_height` identifies the right side of the displayed
equality with the height of \(t(\xi(b))\). Apply the comparison to that
point and \(m^k\), then use `chamberPoint_contracts` for the cocharacter
point and `ContractsBy.pow_iff` for the positive power.

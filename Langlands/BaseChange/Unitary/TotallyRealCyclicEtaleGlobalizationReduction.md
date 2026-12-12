# Cyclic globalization from exact-exponent character prescription

`totallyRealCyclicEtaleGlobalization_of_grunwaldWang` proves
`TotallyRealCyclicEtaleGlobalizationReductionStatement`. Its two named
hypotheses are `hGW : TotallyRealGrunwaldWangStatement` and
`hFrob : UnramifiedCompletionFrobeniusEmbeddingStatement`. Its conclusion
is `TotallyRealCyclicEtaleGlobalizationStatement`.

At each prescribed place, `UnramifiedEtaleCoordinates.exists_frobeniusCycle`
presents the prescribed generator raised to a power \(a\) prime to the
global degree \(n\) as a shift on \(r\) copies of one unramified field of
degree \(d\), where \(rd=n\). At the final coordinate the shift applies
arithmetic Frobenius. The character prescription for this place uses
exponent \(ar\bmod n\).

The character at a prescribed finite place is the normalized valuation followed
by the homomorphism taking a uniformizer to the indicated power of a primitive
complex root of unity. At an auxiliary finite place outside the prescriptions
and above an odd prime, the uniformizer goes to the primitive root itself.
Adding this place preserves the free-place condition, whose witnesses lie
above two.

The realization theorem factors the resulting character through the normalized
Artin map and a faithful character of a finite abelian Galois group. The Artin
image of the auxiliary uniformizer is a generator. Its character value has order
equal to the requested degree, and every Galois element is a power of it because
its character value lies among the same roots of unity. The Galois fixed-field
theorem gives the invariant algebra for this generator. At each prescribed
finite place, triviality on the local units gives unramifiedness. The arithmetic
Artin formula for a uniformizer identifies Frobenius with the prescribed power.
The trivial archimedean character kills the image of the archimedean idèles
under Artin reciprocity. At a ramified infinite place the local symbol of
\(-1\) is nontrivial complex conjugation. The local-to-global formula
therefore gives unramifiedness at infinity, and
`unramifiedInfiniteCyclicSplit` gives the split shift coordinates.

At a prescribed finite place, project the completed tensor onto one completed
field. The hypothesis `hFrob` identifies the action of the global Frobenius
there and embeds that field with its local Frobenius into the completed
unramified field. Surjectivity of the projection and injectivity of the
embedding of the global field into its completion show the local and global
Frobenius have equal order. That order is \(d\) since the global Frobenius is
the \(r\)-th power of \(g^a\). The cyclic coordinates of the completed tensor
for \(g^a\) then have \(r\) factors. Their wrap is the local Frobenius.

The two component fields map onto the same fixed field of the \(d\)-th power
of arithmetic Frobenius. The resulting componentwise isomorphism respects
both the shift and the wrap. Taking an inverse power to \(a\) modulo \(n\)
gives the intertwining identity for the original generators. When the
prescribed algebra is a field, distinct completion factors would give
nonzero elements with zero product in that field. There is thus one prime
above the place, and the degree of its unramified completion is the
dimension \(n\) of the tensor.

The use of an auxiliary place for the exact order and the specialization of
local reciprocity to unramified places follow Artin and Tate, *Class Field
Theory* (2009), Chapter X, §2, pp. 76 and 79–80. The Lean proof uses
`finiteOrderHeckeArtinRealization` and the arithmetic normalization of the
Library's finite Artin map.

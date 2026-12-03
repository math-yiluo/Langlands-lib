# Local non-stability at the auxiliary place

`HenniartAuxiliaryLocalNonstabilityStatement` assumes
`AssociatedSupercuspidalInductionTCStatement` and takes an arithmetic
fundamental class family and normalized local reciprocity. The global
data consist of a CM inducing extension \(D/F\), with compact additive
adelic quotient for \(F\), a cyclic Galois extension \(E/F\), a CM normal
closure of \(D/F\) for the places, and a Galois overfield containing \(D\)
for the relative Weil representation.

The two places \(P,P_s\) and their identifications satisfy
`Harris.IsPairedPlaceConfiguration`. At \(P_s\), \(K\) identifies with
\(F_{P_s.v}\) and \(K'\) with \(D_{P_s.v'}\). A compatible completion
square identifies the completion of \(E\) at the supplied place above
\(P_s.v\) with the cyclic Galois extension \(T/K\). The local fields
\(K'\) and \(T\) lie in the same algebraic closure of \(K\). The Weil
character attached by reciprocity to the auxiliary character at \(K'\)
has exact stabilizer over the Galois closure of \(K'T/K\).

The inducing Hecke character \(\xi\) satisfies
`Harris.IsProposition48ExactStabilizerSpacedDatum` for \(P,P_s\) and
the prescribed local characters. In particular, \(\xi\) has those
components, is algebraic after the parity twist given by \([D:F]-1\),
is relatively regular, and is conjugate-inverse. The maximal real
subfield of \(F\) has even degree over \(\mathbb Q\), and distinct
infinite places of \(D\) above a common place of \(F\) have weights
spaced by at least two in the sense of `IsRelativelySpaced`.

Suppose \(T\not\subseteq K'\) and \(\pi\) is a cuspidal class weakly
induced from \(\xi\). For any Hecke character \(\eta\) of \(F\) whose
kernel is the norm subgroup of \(E/F\), every representative of \(\pi\)
has no supercuspidal component at \(P_s.v\) isomorphic to its determinant
twist by the local component of \(\eta\). The p-adic field, Weil-carrier
and presentation universes are independent.

The proof first transports the kernel of the Hecke component through the
compatible completion square. The determinant norms commute with the
field isomorphisms, so the resulting character of \(K^\times\) has kernel
the actual norm subgroup of \(T\). The joint-closure Mackey obstruction
then gives non-stability of the induction at \(K\).

The auxiliary component condition in the Harris datum identifies the
entire inducing character at \(D_{P_s.v'}\). Geometric reciprocity and the
Weil group comparison identify its induction and the norm-kernel twist
with their counterparts at \(K\). Induction transport explicitly allows
the larger carrier universe of the coinduction over \(K\). Thus the same
non-stability holds for the induction at \(F_{P_s.v}\).

Finally the witnessed relative induction uses the unique inducing place.
If a representative had a twist-stable supercuspidal presentation at
\(P_s.v\), the original and twisted witnessed pairs would give the same
automorphic element. The injective pole comparison would identify their
Weil elements, contrary to the established exact-class non-stability.

The exact-stabilizer argument is derived from Harris (1998), proof of
Lemma 4.7 around (4.12), printed p. 204. The use of associated pairs and
the pole pairing follows Henniart (2000), §§2.2, 2.4 and 2.8,
printed pp. 443–448. The registered sources are
`harris-1998-local-langlands` and `henniart-2000-simple-proof`.

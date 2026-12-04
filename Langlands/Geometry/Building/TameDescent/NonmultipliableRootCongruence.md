# Congruence data for a nonmultipliable root

Let \(B\) be building data for an affine group \(G\) over the maximal
unramified extension \(K\) of a nonarchimedean local field, \(x\) a point
of its apartment, and \(a\) an indivisible relative root with \(2a\) not a
root. Let \(j\colon U\to G\) represent the root subgroup of \(a\). Take
nonnegative real comparison depths \(r,s\) and a positive integer level \(n\)
with \(s\leq r+n\). `NonmultipliableRootCongruenceStatement` asserts that
root congruence data `MoyPrasadRootCongruenceData` for \((B,x,a,r,s,j)\)
exist whose level field equals the prescribed \(n\).
`nonmultipliableRootCongruence` proves it from
`exists_rootCongruenceData_of_not_mem_double`. The two root models start at
the real depths \(r-n\) and \(s-n\), which may be negative.

The root depth model theorem produces smooth models at both starting
depths and describes their congruence subgroups. Since the root is
nonmultipliable, the doubled-root factor is trivial, so the root block is
the root filtration itself. The congruence subgroup of the source model at
level \(2n\) therefore lies in the congruence subgroup of the denominator
model at level \(n\). The smooth homomorphism extension theorem then gives a
homomorphism from the level-\(2n\) source congruence model to the level-\(n\)
denominator congruence model extending the identity of the generic fibre.
Differentiating it gives the inclusion of the corresponding Lie lattices.

## Source

The individual root depth models and their integer shifts are
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition C.5.1 (printed pp. 703–704). The extension of the generic
identity is Corollary 2.10.10 (printed p. 124). Lemma A.5.13(3)–(4)
(printed pp. 636–637) identifies the points and Lie lattices of the
congruence models; through the extended homomorphism this gives the lattice
inclusion. Proposition A.5.19 (printed pp. 641–643) is the congruence
comparison for which the data are used. The registered text is
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.

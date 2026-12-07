# Cases of Corollary II.2.6 of Kazhdan–Patterson

Let \(F\) be a nonarchimedean local field containing a primitive \(n\)-th
root of unity, with \(n\) nonzero in \(F\), and consider a cover of
\(\mathrm{GL}_{r+1}(F)\) by the \(n\)-th roots of unity whose cocycle on the
diagonal torus is the Kazhdan–Patterson pairing with parameter \(c\) for the
Hilbert symbol or its inverse. Kazhdan and Patterson (*Metaplectic forms*,
Corollary II.2.6, p. 127) state that every exceptional representation
\(V_0(\omega')\), realised as the image of the standard intertwining integral
for the longest Weyl element, has a nonzero Whittaker functional when the
number \(N = N(r+1, n, c)\) of Theorem I.3.5 is positive, and a unique one up
to scalars when \(N = 1\). The Library states this as
`KPExceptionalWhittakerExistenceStatement`, with the conclusion at one cover
given by `KPExceptionalWhittakerExistenceAtCover`. This module proves two cases
of it. It does not prove the statement for \(r \ge 1\) when the residue
characteristic divides \(n\).

## Residue characteristic prime to \(n\)

`kpExceptionalWhittakerExistenceAtCover_of_dimensionAtCover` derives the
conclusion at a cover from `KPExceptionalWhittakerDimensionAtCover`, the local
form of Theorem I.3.5: if the space of Whittaker functionals has dimension
\(N\), it is nonzero when \(N > 0\) and has dimension \(1\) when \(N = 1\).
`kpExceptionalWhittakerExistence_of_dimensionStatement` applies this to the
covers of the statement: it shows that `KPExceptionalWhittakerDimensionStatement`
gives the conclusion of Corollary II.2.6 at every cover of the statement over a
field with \(|n|_F = 1\). This is how Kazhdan and Patterson obtain the
corollary in this case. The module does not prove
`KPExceptionalWhittakerDimensionStatement`.

## Covers of \(\mathrm{GL}_1\) in every residue characteristic

`kpExceptionalWhittakerExistenceAtCover_rankZero` proves the conclusion for
\(r = 0\) at every cover as above, with no condition on the residue
characteristic. The proof has three parts.

**The count.** For \(\mathrm{GL}_1\) the Weyl group is trivial, so every
\(m \in \mathbb{Z}\) is a free dot orbit, and the relation
`KPDotOrbitImageRel` defining \(N(1, n, c)\) relates \(m\) and \(m'\) when
\(m' - m\) lies in the lattice \(\Lambda\) of `IsKPWhittakerLatticeVector`,
that is, when \(n\) divides \((m' - m) - (2c + 1)(m' - m) = -2c\,(m' - m)\).
`dvd_two_mul_of_kpFreeDotOrbitImageCount_one_eq_one` proves that \(N = 1\)
forces \(n \mid 2c\): if the quotient has one element, then \(0\) and \(1\) are
equivalent, and induction on the equivalence closure shows that \(n\) divides
\(2c\,(m' - m)\) for all equivalent \(m, m'\).

**Existence.** The lifted upper unipotent subgroup `kpWhittakerSubgroup` is the
range of the section `kpUnipotentSection` on the upper unipotent subgroup, which
is trivial for \(\mathrm{GL}_1\); so the lifted subgroup is trivial
(`eq_one_of_mem_kpWhittakerSubgroup_rankZero`). Every linear form on a
representation of the cover is therefore a Whittaker functional
(`kpWhittakerFunctionals_rankZero_eq_top`). The intertwiner given by the
standard integral is nonzero (`HasKPIntertwiningIntegral.ne_zero`), so its
image is a nonzero space, and its algebraic dual has positive rank
(`rank_kpWhittakerFunctionals_image_pos_rankZero`). This part does not use that
the inducing character is exceptional.

**Uniqueness when \(N = 1\).** Every element of \(\mathrm{GL}_1(F)\) is the
diagonal matrix of its determinant (`eq_diagonalUnits_det_rankZero`), and the
cocycle on two such matrices \(a, b\) is \(H(a, b)^c\), because the product
over pairs \(i < j\) in `torusPairing_apply` is empty. The commutator of lifts
of \(a\) and \(b\) is \(H(a, b)^c H(b, a)^{-c}\), which equals \(H(a, b)^{2c}\)
because the Hilbert pairing and its inverse are skew (`kpHilbertPairing_skew`).
When \(n \mid 2c\) this is \(1\), so the cover is commutative
(`extension_mul_comm_rankZero`). On a commutative cover of \(\mathrm{GL}_1\)
the inducing subgroup of a principal series datum, a maximal commutative
subgroup of the preimage of the torus, equals its centralizer
(`GroupTheory.isMaximalCommutative_iff_centralizer_eq`) and so is the whole
cover. The transformation law `KPPrincipalSeriesCharacter.scalarValue_mul` then
shows that a vector of the principal series is determined by its scalar value
at the identity (`scalarValue_one_injective_of_commute_rankZero`, using
`KPPrincipalSeriesCharacter.scalarValue_injective`). The linear form
`kpImageScalarValueOne`, the scalar value at the identity on the image of an
intertwiner, is therefore injective on the image when the cover of
\(\mathrm{GL}_1\) is commutative. A nonzero image then has dimension \(1\), and
so does its dual (`rank_kpWhittakerFunctionals_image_eq_one_of_commute_rankZero`).

The definition `kpImageScalarValueOne` is stated for covers of
\(\mathrm{GL}_r\) of every rank; the module uses it only for \(\mathrm{GL}_1\).

## Provenance

The statement proved is Corollary II.2.6 of D. A. Kazhdan and S. J. Patterson,
*Metaplectic forms*, Publ. Math. IHÉS 59 (1984), p. 127, and its deduction from
Theorem I.3.5 (p. 79) when \(|n|_F = 1\) follows that paper. The rank-zero
argument is a direct computation for \(\mathrm{GL}_1\) carried out in the
Library's model of covers and principal series; it is not taken from the paper.

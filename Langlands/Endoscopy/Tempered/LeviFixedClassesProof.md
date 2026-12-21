# Fixed inducing classes of a Levi product

`Langlands.Endoscopy.Tempered.leviFixedClasses` proves
[`LeviFixedClassesStatement`](LeviFixedClassesStatement.md) at all eight
universe levels. The index condition in AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §D.2,
p. 181, is \(w_u\pi_M\simeq\pi_M\). The diagram preceding Lemma 6.3.1
on pp. 106–107 illustrates the inverse pullback for a Levi with one general
linear factor and a residual group. The proof here handles a finite product
once the factors, which may already group blocks into cycles, carry the
specified intertwiners.

## Constructing the family

For each index \(a\), take the space \(\bigotimes_i V_{ai}\) in universe
`max b y` and the action
\[
Y_a(m)=\left(\boxtimes_i\rho_{ai}\right)(\alpha(m)).
\]
`FiniteTensor.isAdmissible_external` gives admissibility on the product.
Schur's lemma `admissibleSchur_scalarEndomorphism` makes every
self-intertwiner of each irreducible admissible factor scalar, so
`FiniteTensor.isIrreducible_external` gives irreducibility on the product.
Admissibility pulls back along the topological group isomorphism \(\alpha\)
by `isAdmissible_comp_continuousMulEquiv`. Its surjectivity suffices for
irreducibility by `Induction.isIrreducible_comp_of_surjective`. These actions
therefore form a `CharacterFamily`, with the identity equivalences to \(Y_a\).

## Distinguishing classes in any realization

Fix a family \(L\) and equivalences \(L_a\simeq Y_a\). Suppose that
\(L_a\simeq L_d\) for distinct \(a,d\). Composition gives \(Y_a\simeq Y_d\).
By `equivOfSurjectivePullback` the same linear equivalence intertwines the
external products, since each product group element has a lift under
\(\alpha\).

`WeylBranchPieces.IsSubquotient.of_equiv` exhibits the product at \(d\)
as a subquotient of the one at \(a\). All factors at \(d\) are irreducible,
so `FiniteTensor.isSubquotient_factor_of_external` gives the same subquotient
relation at \(r\). Both factors there are irreducible. Hence
`CuspidalInductionJacquetConstituent.nonempty_equiv_of_isSubquotient` gives
\(\rho_{ar}\simeq\rho_{dr}\). The residual model equivalences now give
\(R_a\circ\beta\simeq R_d\circ\beta\). Applying `equivOfSurjectivePullback`
to \(\beta\) yields \(R_a\simeq R_d\), contradicting residual separation.

## Identifying the fixed indices

At \(r\), `extensionTransport` conjugates the given extension of \(R_a\)
by the equivalence \(\rho_{ar}\simeq R_a\circ\beta\), using
\(\beta\theta_r=\eta\beta\). At every other position an extension is
available by hypothesis. Choose one at each position and apply
`tensorExtension` with scalar \(1\) to obtain an extension for the product
automorphism \(\Theta(g)_i=\theta_i(g_i)\). Since \(\alpha W=\Theta\alpha\),
a second application of `extensionTransport` along \(\alpha\) and
\(L_a\simeq Y_a\) gives an invertible operator \(T\) on the space of \(L_a\).

The equation \(T L_a(m)=L_a(Wm)T\) at \(m=W^{-1}h\) becomes
\[
T L_a(W^{-1}h)=L_a(h)T.
\]
Thus the same operator gives the equivalence required by `FixedClass`
(`fixedOfExtension`). Every \(a\) satisfies this predicate. The inverse of
`Equiv.subtypeUnivEquiv` sends \(a\) to \(a\) equipped with that proof,
and projection recovers \(a\) by definition. This identifies the fixed
classes without choosing a normalization or assigning occurrence weights.

# Root height grading over an arbitrary field

`Langlands.Ngo.principalHeight` proves `PrincipalHeightStatement` from
`Langlands.Ngo.PrincipalTriple`. Write \(T\) for the split maximal torus of
`p`, \(\mathfrak g\) for the Lie algebra of `G`, and \(W_\chi\) for the
adjoint weight space of a character \(\chi\) of \(T\). The key identity
`principalGrade_eq_weightSpace_positiveGm` realizes the height spaces as
character spaces for a single cocharacter. This lets the same proof of
bracket compatibility cover all degrees, including opposite heights.

## Torus weights and the span

By `maximalTorusCentralizer`, the centralizer of \(T\) is the image of \(T\)
as a subgroup functor. Applying
`Lie.mem_torusCentralizer_iff_mem_weightSpace_zero` to dual-number points
identifies its Lie algebra with \(W_0\). This proves
`principalGrade_zero_eq_weightSpace`. For a root \(\alpha\), its height is
nonzero by `RootPairing.Base.height_ne_zero`, so its space lies in the grade
of that height by definition (`rootWeightSpace_le_principalGrade`).

`isInternal_weightSpace_of_isSplitTorus` gives an internal direct sum of
all \(W_\chi\) equal to \(\mathfrak g\). Whenever \(\chi\ne 0\) and
\(W_\chi\ne 0\), the character is a root by the definition of `roots`.
The range equality in `p.isRootDatum` supplies its root index. Thus the
preceding inclusions account for every nonzero summand, proving
`iSup_principalGrade`.

## A cocharacter measuring height

`Langlands.GroupScheme.Reductive.SplitBorelCell` supplies
\(\nu=\texttt{p.positiveCocharacter}\) and a positive integer
\(d=\texttt{p.positiveScale}\) such that
\(\langle\alpha,\nu\rangle=d\,\mathrm{ht}(\alpha)\) for every root.
Write \(\mathfrak g_n=\texttt{principalGrade p n}\). For the action through
`p.positiveGm`, the composite of \(\nu\) with the torus inclusion, we have
\[
  \mathfrak g_n = \mathfrak g(\nu,dn)
  = \sum_{\langle\chi,\nu\rangle=dn} W_\chi,
\]
where \(\mathfrak g(\nu,m)\) denotes the space for the power character
\(t\mapsto t^m\). The second equality is `weightSpace_cocharacter_eq_iSup`.
For the first, the zero character contributes in degree zero, and every root
of height \(n\) has pairing \(dn\). Conversely, if the summand for \(\chi\)
is nonzero, then either \(\chi=0\) and \(dn=0\), or \(\chi\) is a root and
\(d\,\mathrm{ht}(\chi)=dn\). Cancelling \(d\) in the integers gives the
claimed degree in both cases.

The map \(n\mapsto(t\mapsto t^{dn})\) is injective by positivity of \(d\)
and `Gm.powerHom_injective`. Restricting the independence of the
\(\mathbb G_m\) weight spaces along this map gives `iSupIndep_principalGrade`.
The characters are tested on every commutative \(k\)-algebra, so this
argument works even when \(k\) is finite or its characteristic divides \(d\).
`Lie.lie_mem_weightSpace_add` puts the bracket in the character space of
weight \(di+dj=d(i+j)\). Finally, each simple root has height one, so
`RootPinning.rootVector_mem` and closure under finite sums put `principalPlus p`
in \(\mathfrak g_1\).

## Dimensions

In degree zero, `Lie.finrank_zeroWeight_of_selfCentralizing` identifies the
dimension with that of \(\operatorname{Lie} T\). The inclusion is a closed
immersion, hence a monomorphism. The split torus formula
`IsSplitTorus.finrank_characterLattice_eq_lieDimension` now gives the rank
of the full character lattice, including the central toral directions.

For \(n\ne 0\), use the finite subtype of root indices of height \(n\).
The map from this subtype to characters is injective because the root map
is an embedding. The corresponding weight spaces are therefore independent,
and `splitRootLieLine` gives dimension one for each
(`finrank_pinnedRootWeightSpace`). The helper `finrank_iSup_lines` applies
`Langlands.Plancherel.finrank_biSup_eq_sum` to the full finite index set.
The sum of the dimensions is its cardinality. This includes empty height
fibres. If there are no roots, all nonzero degrees vanish and the pinned
sum is the empty sum.

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 and §1.2 p. 9 before Lemma 1.2.1,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
Ngô defines height by the sum of simple-root coefficients and uses the
pinned sum in the principal triple. The grading proved here is an auxiliary
consequence of this setup. Its proof is independent of the characteristic
bound in §1.1 and of the incomplete argument mentioned in §1.2. It makes
no assertion about the existence of the triple or the Kostant section.

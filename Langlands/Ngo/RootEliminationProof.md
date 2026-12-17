# Eliminating root terms by increasing height

`Langlands.Ngo.rootElimination` proves `RootEliminationStatement`. The
induction step uses `Langlands.Ngo.rootTranslation` from the module
`Langlands.Ngo.RootTranslationProof`, which proves
`RootTranslationStatement`: if \(\alpha\) is a root with
\(d\alpha(\xi)\neq 0\) and \(w\) has weight \(\alpha\), then some
\(g\in G(k)\) satisfies \(\operatorname{Ad}(g)\,t=w+t\), and
\(\operatorname{Ad}(g)\,v-v\) lies in the sum of the weight spaces of
weights \(\beta+(m+1)\alpha\), \(m\geq 0\), whenever \(v\) has weight
\(\beta\).

Write \(t\) for `toralVector p ξ`, \(\mathfrak g_\chi\) for the weight
space `weightSpace p.inclusion χ` of a character \(\chi\), and \(e_a\) for
the pinned root vector of a simple root \(a\). Let \(h\) be the integer
functional \(\chi\mapsto\langle\chi,\nu\rangle\), where \(\nu\) is
`p.positiveCocharacter`. By `SplitPinning.latticePairing_root_positiveCocharacter`,
\(h\) is `p.positiveScale` times the height on roots. A simple root has
height one (`RootPairing.Base.height_one_of_mem_support`), so \(h\) is
positive on simple roots (`simple_pos`).

## The filtration

Define the subspaces
\[
 P=\sum_{h(\beta)>0,\ l(\beta)\geq 0}\mathfrak g_\beta,
 \qquad E_n=\sum_{h(\alpha)>n,\ l(\alpha)>0}\mathfrak g_\alpha
\]
(`positive` and `errors n`). The sums run over characters. Then
\(E_n\subseteq P\) (`errors_le`). Moreover \(E_n=0\) once \(n\) is at least
the largest value of \(h\) on roots (`errors_eventually_bot`). Indeed, a
nonzero summand \(\mathfrak g_\alpha\) of \(E_n\) has \(\alpha\neq 0\)
because \(l(\alpha)>0\). So \(\alpha\) is a root, and the range equality in
`p.isRootDatum` gives it a root index. There are only finitely many root
indices.

## Raising the height of an error

Let \(\alpha\) satisfy \(h(\alpha)>n\) and \(l(\alpha)>0\). Suppose that
\(g\) changes every vector of weight \(\beta\) only by vectors of weights
\(\beta+(m+1)\alpha\). Then \(\operatorname{Ad}(g)\,y-y\in E_{n+1}\) for
every \(y\in P\) (`raise`). It suffices to treat \(y\) of a weight
\(\beta\) occurring in \(P\), by induction over the supremum
(`Submodule.iSup_induction`). There \(h(\beta)\geq 1\) and
\(h(\alpha)\geq n+1\) give
\(h(\beta+(m+1)\alpha)\geq n+2\). Also \(l(\beta)\geq 0\) gives
\(l(\beta+(m+1)\alpha)\geq(m+1)\,l(\alpha)>0\).

## Removing one level of errors

Call \(e\) *removable at level \(n\)* (`Removable n e`) if \(e\in P\) and for
every \(y\in P\) some \(g\in G(k)\) and \(z\in E_{n+1}\) satisfy
\[
 \operatorname{Ad}(g)\,(t+y+e)=t+y+z .
\]
The zero vector is removable with \(g=1\) (`removable_zero`). Removable
vectors are closed under addition (`removable_add`): to remove \(a+b\)
from \(t+y\), first remove \(a\) with \(y+b\) as the other term. This gives
an error \(z\in E_{n+1}\subseteq P\). Then remove \(b\) with \(y+z\) as the
other term. The product of the two elements works, with error
\(z+z'\).

Every \(e\in E_n\) is removable at level \(n\) (`removable`). By induction
over the supremum, take \(e=v\) in a single summand
\(\mathfrak g_\alpha\neq 0\) with \(h(\alpha)>n\) and \(l(\alpha)>0\). Then
\(\alpha\) is a root, and the second hypothesis of the statement gives
\(d\alpha(\xi)\neq 0\), since \(l(\alpha)\neq 0\). Apply `rootTranslation`
to \(w=-v\). It gives \(g\) with \(\operatorname{Ad}(g)\,t=t-v\). For
\(y\in P\) we get
\[
 \operatorname{Ad}(g)\,(t+y+v)=t+y+
 \bigl(\operatorname{Ad}(g)(y+v)-(y+v)\bigr).
\]
The last term lies in \(E_{n+1}\) by `raise`, since \(y+v\in P\).

## Iteration and conclusion

Fix \(y\in P\) and \(e\in E_0\). Induction on \(n\) gives \(g\in G(k)\)
and \(z\in E_n\) with \(\operatorname{Ad}(g)(t+y+e)=t+y+z\). At \(n=0\)
take \(g=1\) and \(z=e\). The induction step composes with the element
given by `removable`. At an \(n\) with \(E_n=0\) this shows that
\(t+y+e\) is conjugate to \(t+y\) (`eliminate`).

Let \(S\) be the set of simple roots on which \(l\) vanishes. Put
\(y=\sum_{a\in S}e_a\) (`partialPrincipalPlus p S`) and
\(e=\sum_{a\notin S}e_a\). Each \(e_a\) lies in \(\mathfrak g_a\)
(`RootPinning.rootVector_mem`). Then \(y\in P\) since \(h(a)>0\) and
\(l(a)\geq 0\) by the first hypothesis. Also \(e\in E_0\), since
\(l(a)>0\) for \(a\notin S\). As \(y+e\) is `principalPlus p`
(`Finset.sum_add_sum_compl`), `eliminate` gives the required conjugation.

The bracket \([t,y]\) vanishes (`commute`). By
`Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace`, the adjoint
differential of \(t\) multiplies a vector of weight \(a\) by
\(da(\xi)\). This is zero for \(a\in S\) by the second hypothesis. Then
`Lie.adjointDifferentialLieHom_apply_bracket` identifies this action with
the bracket by \(t\), through the coordinate equivalence of
`Lie.finiteCoordinates G`. Finally, `principalGrade p 0` is by definition
the Lie algebra of the image of the torus inclusion. The vector \(t\) lies
in it because it is the image of \(\xi\).

## Source

The statement is an auxiliary step in the Jordan reduction of Ngô Bảo
Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), §2.3, p. 32 (`ngo-2010-fundamental-lemma-published`). The
argument above is a direct elimination of root terms in order of
increasing height. For a root \(\alpha\) with \(l(\alpha)\geq 0\), the
second hypothesis makes \(l(\alpha)>0\) equivalent to
\(d\alpha(\xi)\neq 0\). Unlike the
nonvanishing of \(d\alpha(\xi)\), it persists after adding weights on which
\(l\) is nonnegative. This persistence keeps the new errors inside
\(E_{n+1}\).

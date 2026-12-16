# The pinned sum and principal height decomposition

Let `p : SplitPinning G` over a field `k` supply a connected reductive group,
a split maximal torus `T`, its reduced root datum, a base and trivializations
of the simple root lines. All Lie vectors here belong to the dual-number
kernel at the identity of the actual group. The bracket is the one of
`Langlands.GroupScheme.Lie.AffineBracket`.

`principalPlus p` is the sum \(e=x^+\) of the nonzero vectors given by
`p.pinning.rootVector` on the simple roots. `principalCentralizer p` is the
linear kernel of \(\operatorname{ad} e\). The spaces `principalGrade p n`
are indexed by integer height, the sum of the simple-root coefficients.
For nonzero \(n\) the space is the sum of the torus weight spaces for all
roots of height \(n\). For \(n=0\) it is the Lie algebra of the image of
\(T\) in \(G\), including the central toral directions.

`PrincipalHeightStatement` asserts that these spaces form an internal direct
sum of the full Lie algebra, that brackets add degrees, and that \(e\) has
degree one. It gives the dimensions in nonzero degree by counting roots and
in degree zero by the rank of the character lattice of \(T\). This statement
applies over any field. It is the graded form of the split torus weight
decomposition, using one-dimensional root spaces, the zero-weight space of
a maximal torus, and additivity of the weights and root heights. These facts
concern characters of the torus acting on all test algebras, so no separation
of eigenvalues after differentiation is required.

`IsPrincipalTriple p h f` requires \(h\in\operatorname{Lie} T\cap
\operatorname{Lie}(G_{\rm der})\) and
\[
 [h,e]=2e,\qquad [h,f]=-2f,\qquad [e,f]=h.
\]
Both memberships use subgroup functors on the ambient group, with
`derivedSubgroup G` for the group-theoretic derived subgroup. The definition
includes a convention for tori. If the root set is empty, the sum is zero,
the third equation forces \(h=0\), and the definition requires \(f=0\).
The last condition matters in characteristic two, when the second equation
would leave \(f\) unrestricted. The file defines the equations and states
the grading properties. It does not assert existence or uniqueness here.

## Source

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8 (field, torus, height), §1.2 p. 9 (pinning,
triple and Lie centralizer around Lemma 1.2.1),
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The explicit grading statement is derived from this setup. Ngô assumes
characteristic zero or \(p>2h_{\rm Cox}\) and uses the maximum root height
\(h_{\rm Cox}-1\). The empty-root convention extends this formulation.
The weaker characteristic argument discussed at the start of §1.2 is
flagged there as incomplete and is not used.

# The principal data under a pinned isomorphism

`Langlands.Ngo.principalIso` proves `PrincipalIsoStatement` from
`Langlands.Ngo.PrincipalTransport`. Let \(i:p\to q\) be an isomorphism of
split pinnings over a field \(k\), and let \(L\) be the differential of its
group isomorphism. Write \(e_p\) for `principalPlus p` and \(H_p\) for
`principalH p`.

## Transport in every characteristic

`SplitPinning.Iso.height_eq` identifies the integer heights of corresponding
roots. Reindexing the finite supremum of \((\operatorname{ht}(a)+1)^+\)
by `i.indexEquiv` therefore preserves the Coxeter bound \(b\), including
its value zero for an empty root system. This gives the equivalence of
`GoodCharacteristic` since the ground field is the same.

On simple roots the index bijection restricts to the supports of the bases.
The equality on pinned root vectors gives \(Le_p=e_q\) after summation.
`Lie.targetMapLinear_lie` then gives
\(L[e_p,x]=[e_q,Lx]\). As \(L\) underlies `Lie.targetEquiv`, injectivity
reflects vanishing and surjectivity gives equality of the image of the Lie
centralizer with the target centralizer.

For a nonzero degree, the linear image commutes with the sum of the root
spaces of that height. The commuting square for the tori and ambient groups
gives `weightSpace_map_of_transport`, and `i.root_eq` identifies each
transported character. Reindexing by the height-preserving bijection gives
`map_principalGrade`. In degree zero `principalGrade_zero_eq_weightSpace`
identifies the torus Lie algebra with the full zero weight space, so the
same weight comparison applies.

The cocharacter lattice isomorphism takes the positive coroot sum to the
positive coroot sum by `i.coroot_eq` and preservation of heights.
`SplitPinning.Iso.cocharacter_comp` identifies the resulting maps into the
target group. Evaluating them on the multiplicative tangent point
\(1+\varepsilon\) gives \(LH_p=H_q\), even without a characteristic bound.

`isPrincipalTriple_map_iff` transports the triple predicate in both
directions. The degree-zero comparison handles toral membership, and
`derivedSubgroup_comap_iso` on dual numbers handles membership in the Lie
algebra of the derived subgroup. Linearity, bracket preservation and
injectivity give the three equations. The root bijection preserves emptiness,
and injectivity reflects the required vanishing of the lowering vector in
that case.

## Why the choice of lowering vector is preserved

For the remaining comparison, suppose \(\operatorname{char} k=0\) or
\(\operatorname{char} k>2b\). The only uniqueness needed is
`principalMinus_unique_of_grade`. Given two degree \(-1\) solutions \(f,g\)
with the same middle element \(h\), put
\(E=\operatorname{ad}(e_p)\), \(F=\operatorname{ad}(f)\) and
\(D=\operatorname{ad}(h)\). The difference \(x_1=f-g\) is in degree
\(-1\), with \(Ex_1=0\) and \(Dx_1=-2x_1\).

For \(x_{n+1}=Fx_n\), the identities at step \(n\ge 1\) are
\[
 x_n\in\mathfrak g_{-n},\qquad Dx_n=-2n x_n,\qquad
 FEx_n=-(n-1)n x_n.
\]
Indeed, \([E,F]=D\) gives \(EFx_n=-n(n+1)x_n\). Applying \(F\) gives
the third identity at the next step. The commutator \([D,F]=-2F\) gives
the second, and `lie_mem_principalGrade` gives the degree.

If \(x_n\ne0\), then \(n<b\). Otherwise every root of height \(-n\) would
have an opposite root of height \(n\), contradicting the definition of \(b\),
so the grade would be zero. For \(1\le n<b\), both \(n\) and \(n+1\) are
nonzero in \(k\) by `Algebra.IsGradedSl2.cast_ne_zero`. Hence \(Fx_n=0\)
forces \(x_n=0\). The Lean proof `lowering_vanishes` inducts on a number
\(m\) of remaining steps with \(b\le m+n\). At \(m=0\) the grade vanishes,
and the induction step applies the preceding implication to \(x_{n+1}\).
Thus \(x_1=0\).

Finally, `principalMinus` chooses a homogeneous solution for the specified
middle element when one exists. The comparisons above send a solution to a
solution. Under the equivalent characteristic bound on the target, homogeneous
uniqueness identifies the image with its chosen solution. If the source has
no solution, surjectivity of \(L\) and reflection of the conditions exclude a
target solution as well. Both definitions then give zero. This proves transport
without assuming existence or uniqueness among arbitrary triples.

## Source and scope

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1 p. 8, §1.2 p. 9 before Lemma 1.2.1, and §1.3.3
p. 11 before (1.3.4), `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
Ngô uses the height bound and the pinned sum to describe the triple and
invokes its invariance under pinning-preserving automorphisms. The comparison
between two split pinnings and the homogeneous uniqueness argument here are
derived from the Library definitions and the Lie bracket identities. This
proof concerns isomorphisms over one field and makes no assertion about the
Kostant section.

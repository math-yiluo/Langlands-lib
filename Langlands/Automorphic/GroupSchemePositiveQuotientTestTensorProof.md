# Finite coset expansion of compactly supported positive quotient tests

The theorem `groupSchemePositiveQuotientTestTensor` proves
`GroupSchemePositiveQuotientTestTensorStatement`. Write \(p\) for
`normOneProjection`, the projection of the adelic group onto the norm-one
group along the positive split centre, and \(D\) for the topological group
isomorphism `normOneProduct` from the product of the infinite norm-one
subgroup and the finite adelic group onto the norm-one group. A quotient
test is a compactly supported continuous function \(f\) on the norm-one
group for which `IsPositiveQuotientTestFunction` holds. This means that
the pullback \(f\circ p\) is continuous and plot-smooth on every infinite
slice and is invariant under an open subgroup of finite points acting on
the right and under another acting on the left.

## Slices in product coordinates

Three facts about product slices are used in both directions.

- **Smoothness.** `groupSchemePositiveQuotientSmoothness` (the
  quotient smoothness theorem) says that plot-smoothness of every
  infinite slice of \(f\circ p\) is equivalent to smoothness of every
  slice \(a\mapsto f(z\,a)\), for \(z\) a norm-one point and \(a\) in the
  infinite norm-one subgroup (`normOneInfiniteSlice`). By
  `normOneProduct_infinite` and the multiplicativity of \(D\), this slice
  at \(z=D(x_0,y_0)\) is \(a\mapsto f(D(x_0a,y_0))\). Left multiplication
  is smooth in the Lie group structure of the supplied `NormOneLieAtlas`
  (`contMDiff_mul_left`). So the condition is equivalent to smoothness of
  \(x\mapsto f(D(x,y))\) for every finite adelic point \(y\).
- **Compact support.** The map \(x\mapsto(x,y)\) is a closed embedding
  and \(D\) is a homeomorphism. Hence every slice \(x\mapsto f(D(x,y))\)
  has compact support (`HasCompactSupport.comp_isClosedEmbedding`).
- **Finite points.** By `normOneProduct_finite`, \(D(1,k)=p(k)\) for a
  finite adelic point \(k\).

## Quotient tests have the coset expansion

Let \(K\) be the open subgroup giving right invariance of \(f\circ p\).
Put \(L=K\cap K_c\), where \(K_c\) is
`FiniteAdelicGroupPoints.compactOpenSubgroup`. Then \(L\) is open, and it
is compact because it is a closed subset of \(K_c\)
(`FiniteAdelicGroupPoints.isCompact_compactOpenSubgroup`). The map
sending a norm-one point \(z\) to the coset of the finite coordinate of
\(D^{-1}(z)\) in \(G(\mathbb A_{F,f})/L\) is continuous. Its target is
discrete because \(L\) is open, so the image \(S\) of the compact support
of \(f\) is finite (`IsCompact.finite_of_discrete`). The slices at the
chosen representatives \(q.\mathrm{out}\) of the cosets \(q\in S\) are
compactly supported and smooth by the facts above.

Fix \(x\) and \(y\), and let \(q\) be the coset of \(y\). If \(q\in S\),
then \(y=q.\mathrm{out}\,k\) with \(k\in L\subseteq K\). Right invariance
of \(f\circ p\) under \(k\), applied at the adelic point with
coordinates \((x,q.\mathrm{out})\), gives
\(f(D(x,y))=f(D(x,q.\mathrm{out}))\). Only the indicator of \(q\) is
nonzero at \(y\), so the coset sum equals this value. If \(q\notin S\),
then \(D(x,y)\) is outside the support of \(f\), so \(f(D(x,y))=0\), and
every indicator in the sum vanishes at \(y\). This proves the stated
coset sum.

For the tensor form, take as infinite factors the slices at the
representatives, viewed as compactly supported continuous functions, and
as finite factors the coset indicators. A coset \(q\) is clopen, being
the preimage of a point of the discrete quotient. It equals the
translate \(q.\mathrm{out}\,L\) and is therefore compact. Its indicator
`LocallyConstant.charFn` is thus a `SchwartzBruhat` function, and it agrees
pointwise with the indicator in the statement. Reindexing the finite sum
over \(S\) by `Fintype.equivFin` gives the separated products.

## Separated sums are quotient tests

Let \(b\) be a `SchwartzBruhat` function on a topological group. The
right translations fixing \(b\) form a subgroup, and the proof shows it
is open. Since \(b\) is locally constant, the set of pairs \((k,y)\) with
\(b(yk)=b(y)\) is open. This set contains \(\{1\}\times
\operatorname{tsupport} b\), and the topological support is compact. The
generalized tube lemma (`generalized_tube_lemma`) therefore gives an open
\(V\ni 1\) and an open \(W\supseteq\operatorname{tsupport} b\) with
\(b(yk)=b(y)\) for \(k\in V\) and \(y\in W\). Let \(k\in V\cap V^{-1}\). If
\(y\) is in the support, the equality holds. If \(y\) is not but \(yk\)
is, apply the tube to the pair \((k^{-1},yk)\). If neither is, both
values are zero. So the subgroup contains a neighbourhood of the identity
and is open (`Subgroup.isOpen_of_mem_nhds`). Applying this to
\(y\mapsto b(y^{-1})\) gives an open subgroup of left translations
fixing \(b\).

Suppose now \(f(D(x,y))=\sum_j a_j(x)\,b_j(y)\) with each \(a_j\) smooth.
Let \(R'\) and \(L'\) be the intersections of the right and the left
levels of the finitely many \(b_j\) (`OpenSubgroup.iInfOfFinite`).

- The pullback \(f\circ p\) is continuous.
- For fixed \(y\), each summand \(x\mapsto a_j(x)\,b_j(y)\) is \(a_j\)
  followed by the continuous real-linear map
  \(w\mapsto b_j(y)\,w\) on \(\mathbb C\), hence smooth. So every slice
  \(x\mapsto f(D(x,y))\) is smooth, and the smoothness equivalence above
  gives plot-smoothness of every infinite slice of \(f\circ p\).
- For an adelic point \(g\), write \(p(g)=D(x,y)\). For \(k\in R'\),
  multiplicativity of \(p\) and \(D\) and \(D(1,k)=p(k)\) give
  \(p(gk)=D(x,yk)\). So \(f(p(gk))=\sum_j a_j(x)\,b_j(yk)
  =\sum_j a_j(x)\,b_j(y)=f(p(g))\). The same computation with
  \(p(kg)=D(x,ky)\) gives left invariance under \(L'\).

Hence \(f\) is a quotient test.

## Correspondence with the source

Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
define \(C_c^\infty(A_G\backslash G(\mathbb A_F))\) as the algebraic
tensor product
\(C_c^\infty(A_G\backslash G(F_\infty))\otimes C_c^\infty(G(\mathbb
A_F^\infty))\) in (6.1), printed p. 158 (PDF p. 172). They use this
space again in §9.1 following (9.2), printed p. 240 (PDF p. 252). The
Library condition `IsPositiveQuotientTestFunction` is intrinsic instead:
smooth infinite slices together with open finite levels on both sides.
The theorem shows that, for compactly supported continuous functions, the
intrinsic condition agrees with the tensor description. In the Lean
statement the quotient \(A_G\backslash G(\mathbb A_F)\) is replaced by the
norm-one group through \(p\), following §2.6, (2.19)–(2.22) and
Lemma 2.6.2, printed pp. 68–69 (PDF pp. 85–86). The infinite factor lives
on the infinite norm-one subgroup, the first coordinate of \(D\). The
source gives the tensor description as a definition, so it contains no
proof of this comparison. Literature ID
`getz-hahn-2024-automorphic-representations`. Retained PDF SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

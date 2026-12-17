# Finite étale representation of the Picard kernel

`Langlands.Ngo.Hitchin.neutralKernel` proves `NeutralKernelStatement`.
The motivation is the description of the kernel by sections of a
quotient supported at finitely many points in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), proof of Lemma
4.10.2, pp. 71–72. The Lean proof constructs the representing scheme and
the classification of reductions directly.

Let \(X\) be irreducible, topologically noetherian and locally of finite
type over an algebraically closed field \(k\). Let \(i:J\to K\) be a
neutral inclusion with \(K\) smooth, affine and commutative. The neutral
inclusion hypotheses supply a dimension bound of one and a nonempty
open with connected residue fibres. Its complement \(D\) is a finite
set of closed points. `NeutralKernelLabels` provides the finite abelian
group \(M=\prod_{v\in D} C_v\) of component choices.

## Descent of the components

Take any test scheme \(T\) over \(k\) and put \(Y=T\times_k X\). A
reduction \(R\) consists of a \(J_Y\)-torsor \(p:P\to Y\) with an
equivariant map to \(K_Y\). Over \(v\in D\) the component of this map
is constant on the points above a fixed \(y\in Y\). Indeed, any two
such points lift together to \(P\times_Y P\). Simple transitivity
relates the two projections by a translation, which preserves the
component (`invariant`).

In `descend`, surjectivity lets us choose a point above every point
of \(Y\). The component value on the fibre over \(v\) is independent
of this choice. Its level sets there are closed in \(Y\) because their
preimages are closed in \(P\) and \(p\) is an open quotient map by
flatness, local finite presentation and surjectivity. Pulling back to
\(T\) via `atPoint` gives closed level sets for a finite-valued
function, hence local constancy. Surjectivity and the inverse identities
in `atPoint` give uniqueness. `classify` takes the finite tuple of
these functions, yielding the unique locally constant map
\(d_R:|T|\to M\) whose prescribed open locus contains the image of \(R\).

## Representation and multiplication

`NeutralKernelOpen` constructs an open reduction for every tuple.
Factorization through the open reduction for \(d_R\) identifies \(R\)
with it. An isomorphism of reductions preserves the image condition.
Thus `code_eq_iff` and `code_surjective` give the bijection on
isomorphism classes, and `thin` gives uniqueness of arrows. In
`code_restrict` the projection formula for the restricted equivariant
map and the pullback squares show that restriction along any
\(U\to T\) precomposes \(d_R\) by the same map on points.

`group` takes the constant finite group scheme on \(M\). Its sections
are locally constant functions by `ConstantFinite.sectionMulEquiv`,
so they commute on every test. `represents` combines the bijection on
classes with the section equivalence. The restriction formula and
`ConstantFinite.comp_sectionOf` give naturality.

For reductions \(R,S\), take the open model \(Q\) for \(d_Rd_S\).
The product of the equivariant maps on representatives lands in this
open by `val_mul`. Its lift is natural and equivariant in each variable,
as can be checked after composition with the open immersion. Affineness
of \(J\) and base change allow the torsor twisting theorem to supply the
contracted product. `ContractedProduct.existsUnique_hom` induces the
arrow from this torsor to the torsor of \(Q\) with the multiplication
identity required by `IsKernelProduct`. Finally `sectionOf_mul` gives
the identity on represented points. `representation` assembles these
data and `finite_etale` applies the finiteness and étaleness of the
constant group scheme.

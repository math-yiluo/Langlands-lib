# Quasi-compactness of the global compatible action scheme over an affine chart

Let \(R\) be a Noetherian ring with a map \(s\colon\operatorname{Spec}R\to
\operatorname{Spec}\mathcal O_{K,T_0}\) to the \(T_0\)-integers of the CM field
\(K\), and let \(B\) be an abelian scheme over \(\operatorname{Spec}R\) with a
dual witness \(W\) and a homomorphism \(\lambda\colon B\to B^\vee\). Choose a
`ProjectiveEndomorphismGraphPieces` presentation \(G\) of the relative
endomorphisms of \(B\) on a module \(M\). Its scheme \(E_0\) represents the
relative endomorphisms on all tests and is the union of the open pieces
\(G.\mathrm{opens}(q)\) indexed by rational polynomials \(q\), each finite over
the base (`open_isFinite`). Over \(E_0\) the Library's
`globalRelativeActionLocus` is the scheme \(Z\) classifying actions \(a\) of the
integral Harris order \(\mathfrak O\) on \(B\) that satisfy the equation
\(\lambda\circ a(x^*)=a(x)^\vee\circ\lambda\) for every \(x\in\mathfrak O\),
where \(x\mapsto x^*\) is the integral involution of the order and \(a(x)^\vee\)
is the dual endomorphism of \(B^\vee\), together with the Lie determinant
condition for a polynomial \(f\) over \(\mathcal O_{K,T_0}\). Since \(\lambda\) is
an arbitrary homomorphism here (it may be \(0\)), this equation is not in general
a compatibility with a Rosati involution; that reading only applies once
\(\lambda\) is a polarization, as in the last section.

## Bounded action schemes

`actionTupleInclusion` is the closed immersion of \(Z\) into the product
\(\prod_i E_0\) indexed by the integral basis \((b_i)\) of \(\mathfrak O\): the
inclusion of \(Z\) into the scheme of all actions, followed by the coordinates
\(b_i\mapsto\) endomorphism. Given one polynomial \(q_i\) for each basis index,
`scheme` is the pullback of this closed immersion along the product of the open
pieces \(G.\mathrm{opens}(q_i)\to E_0\). A finite product of finite schemes over
the base is finite and a closed immersion is finite, so `scheme_isFinite` shows
that this bounded scheme is finite over \(\operatorname{Spec}R\). `inclusion`
forgets the bounds.

`actionOf` is the compatible action classified by a map from a locally
Noetherian test into \(Z\), through `globalRelativeActionLocusHomEquiv`.
`coordinate_classifies_basis` identifies the \(i\)-th coordinate of such a map
with the endomorphism given by \(b_i\) under the classified action, read through
`comparisonAllTests`. `factors_iff` says that a map \(T\to Z\) over the base
factors through the bounded scheme exactly when every coordinate map
\(T\to E_0\) has image in the piece of \(q_i\). One direction is the pullback
square; for the other, each coordinate lifts through its open piece and the
lifts assemble into a map to the product and then to the pullback.

## The Rosati bound

Now let \(a\) be an ordinary polarized datum (`Datum P (Spec R) g d m`) with
polarization \(\lambda=a.\mathrm{polarization}\) and dual witness
\(a.\mathrm{dualWitness}\), and let the module \(N\) of the graph piece
presentation \(H\) be isomorphic to the cubic bundle of \(a\).
`boundedLabelTuples g d` is the set of polynomial tuples \((q_i)\) with
\(q_i\in\) `cubicGraphBoundedLabels g d b_i b_i^*`, where \(b_i^*\) is the image
of \(b_i\) under the integral involution of the Harris order. It is finite
(`boundedLabelTuples_finite`), since each factor is finite by
`cubicGraphBoundedLabels_finite`.

`exists_mem_range_inclusion` shows that every point \(z\) of \(Z\) lies in the
image of the bounded scheme of some tuple in `boundedLabelTuples g d`. The proof
takes the geometric point of \(Z\) at \(z\) given by an algebraic closure of the
residue field and the action classified there. Its Rosati compatibility at
\(b_i\) is the hypothesis of `exists_cubicGraphBoundedLabel`, which places the
classified endomorphism of \(b_i\) in the piece of a bounded label \(q_i\); the
residue field may have any characteristic. By `coordinate_classifies_basis` and
`factors_iff` the geometric point factors through the bounded scheme of
\((q_i)\), and its closed point maps to \(z\).

`quasiCompact_globalRelativeActionLocus` concludes that \(Z\) is quasi-compact
over \(\operatorname{Spec}R\): over an affine base this means that \(Z\) is
quasi-compact, and \(Z\) is the finite union of the images of the bounded
schemes, each quasi-compact since it is finite over the quasi-compact base.

## Source

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §5, defines the moduli problem by abelian schemes with a
polarization, an action of the order compatible with the Rosati involution and
satisfying the determinant condition, and a level structure. On printed p. 391
he reduces its representability for small level to relative representability
over Mumford's moduli space, using that the endomorphism functor of a projective
abelian scheme over a locally Noetherian base is represented by a disjoint union
of projective schemes. On printed p. 392 he concludes that the moduli scheme is a
finite disjoint union of projective schemes over Mumford's space, hence of finite
type, from its smoothness and the finiteness of the set of connected components
of its complex points. The module here proves the corresponding finiteness for
the compatible action scheme over an affine chart by a different route, bounding
the graph polynomials of the basis endomorphisms through the Library's
`HarrisCubicGraphBoundedLabels`; this route is derived and does not appear in the
source.

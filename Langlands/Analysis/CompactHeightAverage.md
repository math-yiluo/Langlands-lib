# Finite-dimensional families from compact averages

Let \(K\) be a compact topological group with a finite left-invariant Borel
measure \(\mu\). For a homomorphism \(i:K\to G\) and a continuous complex
weight \(w\), `rightAverage` denotes
\[
 P_w f(x)=\int_K w(k)f(xi(k))\,d\mu(k).
\]
`weightCLM` is the continuous linear functional on \(C(K,\mathbb C)\) given by
integration against \(w\). Its norm is at most \(\|w\|_\infty\mu(K)\).

A finite weight belongs to `CompactRepresentativeWeights.finiteWeights`, so
its left translations span a finite-dimensional complex space. Left invariance
of the measure gives \(P_w f(xi(u))=P_{L_u w}f(x)\), where
\(L_u w(k)=w(u^{-1}k)\) (`rightAverage_mul`). For continuous \(i\) and \(f\)
on topological groups, the average depends linearly on the weight. Thus a
finite weight yields an average whose right translates by \(i(K)\) span a
finite-dimensional space (`finite_rightAverage`).

## A varying multiplier

`finite_rightAverage_mul` treats a continuous \(f\) whose right translates by
\(i(K)\) span a finite-dimensional space. Suppose \(A_z:G\to\mathbb C\) is
continuous for each parameter \(z\). Assume every \(x\in G\) has a decomposition
\(x=b\,i(u)\) for which \(A_z(b\,i(k))=A_z(i(k))\) for all \(k,z\). Then for
one fixed finite weight \(w\) the functions \(P_w(A_z f)\), as \(z\) varies,
span a finite-dimensional space. This formulation is motivated by multipliers
built from Iwasawa height increments, which are invariant under left
multiplication by upper triangular elements. The argument needs no regularity
in \(z\) and no finiteness hypothesis on the translates of \(A_z\).

Choose decompositions for all \(x\). Substitution of \(u^{-1}k\) for \(k\)
gives the formula
\[
 P_w(A_z f)(x)=\int_K w(u^{-1}k) f(b\,i(k)) A_z(i(k))\,d\mu(k).
\]
The functions \(k\mapsto f(b\,i(k))\) lie in a fixed finite-dimensional space.
Indeed, the functions of \(x\) obtained by fixing \(k\) lie in the pullback of
the translate span along \(x\mapsto b\). Transposing the variables preserves
finite rank by evaluation against the dual of this span. The map from
continuous functions to functions is injective, so the same dimension bound
holds in \(C(K,\mathbb C)\). Multiplying by the translates of \(w\) still
gives a finite-dimensional space. Integration against \(A_z\circ i\) on this
space is a linear functional. Evaluating these functionals on the products
gives the claimed finite rank. `finite_average` proves this argument for
arbitrary compact coordinates.

## Separation

For a Hausdorff compact group and a Haar measure inner regular by compact sets on sets
of finite measure (with `Measure.InnerRegularCompactLTTop`), `eq_of_finiteWeights`
shows that the integrals against all finite weights determine a continuous
function. By `Langlands.Archimedean.dense_finiteWeights_of_haar` and continuity
of the pairing, one can test the difference against its complex conjugate.
Its squared norm has integral zero, so continuity and positivity on nonempty
open sets force the difference to vanish everywhere.

# Proof of finiteness in one realized Weyl cocycle fibre

`Langlands.GroupScheme.maximalTorusWeylFibre` proves
`MaximalTorusWeylFibreStatement.{u}` for arbitrary `u`. The inputs are
`MaximalTorusTransporterDescentStatement.{u}` and the finiteness assertion
`HasFiniteGaloisH1 F K S₀.toGrp` at the chosen representative torus.

This is an internal step toward the characteristic-zero finiteness assertion
in David Renard, *Représentations des groupes réductifs p-adiques*, 9 July
2026, V.2.1, printed p. 104 (PDF p. 110), source ID
`renard-2026-representations-groupes-reductifs-padiques`, SHA-256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
The argument below derives the reduction from the Library's transport,
centralizer and Galois point results. The helper theorems are in
`Langlands.GroupScheme.MaximalTorusWeylFibre`.

## Changing the source torus

Write \(i:T\to G\), \(j_0:S_0\to G\), \(j:S\to G\) for the embeddings.
Suppose \((h,e_0)\) and \((g,e)\) transport \(i_K\) to \((j_0)_K\) and
\(j_K\), respectively. In `transporter_mul_inv`, inverting the first
commuting square by `torusTransport_inverse_square` and composing it with
the second gives a transporter from \((j_0)_K\) to \(j_K\) with point
\(x=gh^{-1}\) and isomorphism \(e\circ e_0^{-1}\). This composition works
over an arbitrary base scheme.

For \(c_g(\sigma)=g^{-1}\sigma(g)\) and likewise for \(h\), the group identity is
\[
 x^{-1}\sigma(x)=h\bigl(c_g(\sigma)c_h(\sigma)^{-1}\bigr)h^{-1}.
\]
`difference_mem` starts with equality of the two Weyl values at \(\sigma\).
Both representatives are in the normalizer by
`inv_mul_rationalConjugate_mem_normalizerPoints_of_transporters`.
`QuotientGroup.eq_iff_div_mem` puts their quotient in `centralizerPoints`
for \(i_K\). Then `mem_centralizerPoints_transport` carries it by
\(\operatorname{Int}(h)\) to `centralizerPoints` for \((j_0)_K\).
`maximalTorusCentralizer` identifies the centralizer of \(j_0\) over \(F\)
with its range as a subgroup functor. Both sides commute with base change
by `torusCentralizer_baseChange` and `SubgroupFunctor.range_baseChangeHom`.
Evaluating at the base point test scheme gives membership in the image of
\(S_0(K)\to G(K)\).

## Lifting with the given Galois action

Write \(p=(j_0)_K\) also for the map of points. `lift_cocycle` chooses a
preimage \(c(\sigma)\) for each \(x^{-1}\sigma(x)\). The base change of the
closed immersion is a monomorphism, so \(p\) is injective on points.
Since \(j_0\) is defined over \(F\), `rationalConjugate_naturality` gives
\(p(\sigma(t))=\sigma(p(t))\) for the action on the actual \(S_0\).
After applying \(p\), the cocycle law becomes
\[
 x^{-1}\sigma\tau(x)=x^{-1}\sigma(x)\,\sigma(x^{-1}\tau(x)),
\]
which follows by cancellation and `rationalConjugate_mul`. Injectivity
also gives \(c(\sigma)=1\) whenever \(\sigma\) fixes \(x\).
For an algebraic extension \(K/F\), `exists_cocycle` applies
`GaloisPointComparison.exists_finite_fixing_rationalPoints` to the singleton
family with value \(x\). Affineness and smoothness of \(G\) supply the
geometric hypotheses. The resulting finite intermediate field gives the
fixing subgroup required by `IsFiniteGaloisCocycle`.

## Choosing representatives and descending

Take a finite list \(r_a\) supplied by `HasFiniteGaloisH1`. At index \(a\)
the proof considers maximal embeddings with a transporter in the specified
fibre and a point \(t\in S_0(K)\) satisfying
\[
 x^{-1}\sigma(x)=p\bigl(t^{-1}r_a(\sigma)\sigma(t)\bigr)
 \quad\text{for all }\sigma.
\]
It chooses such an embedding whenever one exists and repeats \(j_0\) at
unused indices. Every transporter in the fibre gives a lifted cocycle and
hence at least one such index. In particular, there is no need to realize
all torus cohomology classes by embeddings.

For two realizations with transporters \(x,y\) out of \(S_0\) and witnesses
\(t,t'\) at the same index, `conjugate_of_common_representative` uses
\(n=p(t^{-1}t')\). It centralizes \((j_0)_K\) since the image of a
commutative group scheme centralizes itself. Thus it normalizes that torus.
Naturality of \(p\) and cancellation give
\[
 y^{-1}\sigma(y)=n^{-1}\bigl(x^{-1}\sigma(x)\bigr)\sigma(n).
\]
The descent implication at source \(S_0\) yields `SubgroupConjugate` from
the given embedding to the chosen one, including the isomorphism of the
possibly different source groups over \(F\). This proves the finite cover
for the fixed projected function.

## Local fields

`Langlands.GroupScheme.maximalTorusWeylFibre_local` specializes the reduction
to nonarchimedean local fields of characteristic zero. It applies
`maximalTorusTransporterDescent` and uses `IsMaximalTorus.hasFiniteGaloisH1`
for \(j_0\). Thus the local conclusion needs only the group, maximal tori
and chosen transporter over the algebraic closure, with the same pointwise
equality of projected cocycles in the covering property.

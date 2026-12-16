# Galois action on the Weyl quotient of a base-changed torus

Let \(K/F\) be an extension of fields in one universe. Given a homomorphism
\(i:T\to G\) over \(F\) from a commutative group scheme, write \(N\) and
\(Z\) for the normalizer and centralizer points of \(i_K\). The definitions
refer to the conjugation equation of group scheme maps. In particular,
centralizing means inducing the identity on the source of that equation.
Write \(W=N/Z\), the Library's `relativeWeylGroup` of \(i_K\).

## Action and cocycle law

`torusWeylGaloisAction F K i` is a homomorphism from
\(\operatorname{Aut}_F K\) to `MulAut` of \(W\). The construction uses
[`normalizerGaloisAction`](NormalizerGaloisAction.md) on \(N\).
Transport of the identity automorphism of the source is the identity, by
functoriality of base change and cancellation of the descent isomorphism
with its inverse. This proves `rationalConjugate_mem_centralizerPoints`.
The resulting inclusion of the image of the normal subgroup into itself
is an equality by applying the inverse automorphism. `QuotientGroup.congr`
gives the induced automorphisms. Checking the group laws on representatives
suffices by surjectivity. `torusWeylGaloisAction_mk` identifies the action
on a class with the class of the transformed point.

Suppose \(g\in G(K)\) carries \(i_K\) to \(j_K\) through a specified
isomorphism of commutative group schemes. For the
[projected transporter differences](TorusTransporterWeylCocycle.md)
`torusTransporterWeylCocycle_mul` proves the cocycle law by projecting
an identity in \(N\),
\[
 g^{-1}(\sigma\tau)(g)
 = g^{-1}\sigma(g)\,\sigma\bigl(g^{-1}\tau(g)\bigr).
\]
The identity follows from `rationalConjugate_mul`, preservation of products
and inverses, and cancellation. This part requires neither a finite quotient
nor an algebraic extension.

## Finiteness

Assume \(K/F\) is algebraic, \(G\) is affine and locally of finite type,
and \(W\) is finite. `torusWeylGaloisAction_finite_fixing` chooses one
normalizer representative for each element of \(W\). By
`GaloisPointComparison.exists_finite_fixing_rationalPoints`, one finite
intermediate field has a fixing subgroup fixing all these points. The
formula on classes shows that this subgroup acts trivially on \(W\).

`finite_geometricWeylGroup` proves the required finiteness when \(K\) is
an algebraic closure, \(G\) is connected reductive and \(i\) embeds a
maximal torus over \(F\). The proof uses `maximalTorusBaseChangeForward`
and `IsConnectedReductive.baseChange_of_algebraicExtension`. The torus
splits over the algebraically closed field by the relative torus comparison.
Thus [`finite_relativeWeylGroup_of_isMaximalTorus`](ReductiveWeylFaithfulness.md)
applies to the actual quotient over \(K\). The argument imposes no
splitness over \(F\).

These are internal deductions from the indicated group scheme results
and the group quotient construction. They apply to the Weyl group step
in finiteness of rational conjugacy classes of maximal tori.

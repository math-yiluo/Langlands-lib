# Integral factors of rational normalizer points

Let \(R\) be a valuation ring complete for its maximal ideal, with finite residue
field and fraction field \(K\). Let \(T\hookrightarrow G\) be a closed fibrewise
maximal torus in a reductive group scheme over \(R\). The lemma
`exists_torus_integral_factor` writes each point \(g\) of the scheme normalizer
on the generic fibre as \(t x_K\) in \(G(K)\), where \(t\in T(K)\) and
\(x\in G(R)\). The conclusion uses the identification of generic-fibre points
with maps from \(\operatorname{Spec} K\) over \(\operatorname{Spec} R\).

## Proof

Use `weylGroupSchemeFiniteEtale` to obtain the closed normalizer \(N\) and
the flat surjection \(q:N\to W\) onto the finite étale Weyl group scheme.
The centralizer of the maximal torus is \(T\), so \(T\) factors through \(N\)
by a monomorphism \(i\). For any test scheme and points \(a,b\) of \(N\),
\(q(a)=q(b)\) holds precisely when \(a^{-1}b\) belongs to the image of \(i\).
Indeed, the kernel description gives membership in the centralizer after
mapping to \(G\), and the monomorphism \(N\to G\) allows cancellation there.

The morphism \(q\) is quasi-compact since \(N\) is affine over the base and
\(W\) is separated over it. Finiteness makes \(W\) proper. The torus is smooth
and affine with connected special fibre. Normalizer representability commutes
with base change, so the given point comes from \(n\in N(K)\). Apply
`IntegralParabolicCovering.exists_mul_rationalPoint` to \(N,T,q,i\).
This extends \(q(n^{-1})\) by properness and lifts the integral section to
\(b\in N(R)\) by the integral torsor lifting theorem. The fibre criterion now
gives \(n b_K\in i(T(K))\), so \(n=i(t)b_K^{-1}\). Mapping this equality to
\(G\) gives the claimed order of factors.

## Origin

The finite étale quotient is the one in B. Conrad, *Reductive group schemes*
(2014), Proposition 3.2.8, printed p. 96, source
`conrad-2014-reductive-group-schemes`. The factorization is a consequence of
that quotient and the integral covering argument. It supplies the integral
representatives used for the compact subgroup in W. Casselman, *The unramified
principal series of p-adic groups I. The spherical function* (1980), §1,
printed p. 391, in the setting of a reductive integral model with maximal torus.

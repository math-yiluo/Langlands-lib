# Normalized constant terms and regular descent for unitary similitudes

The module uses the unramified unitary similitude datum \(D\) with base field
\(F\), quadratic coefficient algebra \(A/F\), and upper cyclic étale algebra
\(L/F\) with generator \(\sigma\). A `StandardLeviShape` specifies a standard
parabolic \(P=M'U\) on the base group \(G\). `standardParabolic` and
`parabolicRadical` pull back the block upper triangular and block
upper unitriangular subgroups in each matrix factor. The Levi is
`standardLevi`, and its Borel radical `leviBorelRadical` is \(N\cap M'\).
`upperLeviShape` pulls the block data back along the map of coefficient
factors, and `leviAction` restricts the cyclic action to the upper Levi.

## Normalizations

Write \(K\) for the ambient hyperspecial subgroup. The compact average uses
the restriction of `normalizedHaar` to \(K\). The Levi and radical Haar
measures give their intersections with \(K\) volume one.
`parabolicModulus` is the factor by which conjugation by \(m\) scales
volumes on \(U\). Thus `normalizedConstantTerm` is
\[
 f^{(P,\theta)}(m)
   = \delta_P(m)^{1/2}\int_U\int_K f(k^{-1}mu\,\theta(k))\,dk\,du.
\]
The base formula uses \(\theta=\mathrm{id}\). The upper formula uses
\(\theta=\sigma\) and the upper measures and modulus. For a spherical
upper function, right invariance makes the integrand independent of the
choice between these twists.

`relativeDiscriminantAbs` represents
\[
 |D_{G/M'}(\gamma)|_F
   = \big|\det(1-\operatorname{Ad}(\gamma^{-1})
               \mid \operatorname{Lie}(G)/\operatorname{Lie}(M'))\big|_F .
\]
In matrix coordinates the operator fixes the diagonal-block subspace
and acts by \(1-\operatorname{Ad}(\gamma^{-1})\) on the off-block subspace.
The latter is the \(A\)-scalar extension of the relative Lie algebra.
Taking the determinant over \(F\) of the matrix-space operator therefore
squares the relative determinant, since the norm to \(F\) of a base scalar
in the quadratic algebra is its square. The definition takes the square
root of the normalized absolute value of this matrix-space determinant.
The same description applies when \(A\) is split.

## Statements

- `UnramifiedSimilitudeConstantTermDescent` fixes \(\gamma\in M'(F)\)
  regular semisimple in \(G\). It asserts that \(f^{(P,\mathrm{id})}\) is
  Schwartz–Bruhat and
  \[
   O^G_\gamma(f)=|D_{G/M'}(\gamma)|_F^{-1/2}
                   O^{M'}_\gamma(f^{(P,\mathrm{id})}).
  \]
- `UnramifiedSimilitudeTwistedConstantTermDescent` uses an upper
  \(\delta\) in the corresponding Levi with a regular base norm
  \(\gamma\) in \(M'\). `IsLeviNormOf` imposes the scalar multiplier norm
  equation and aligns the cyclic matrix norm of \(\delta\) with the
  matrix of \(\gamma_L\) by a block-diagonal frame in the ambient matrix
  group. The statement asserts that \(\phi^{(P_L,\sigma)}\) is
  Schwartz–Bruhat and
  \[
   \operatorname{TO}^{G_L}_{\delta,\sigma}(\phi)
      = |D_{G/M'}(\gamma)|_F^{-1/2}
          \operatorname{TO}^{M'_L}_{\delta,\sigma}
             (\phi^{(P_L,\sigma)}).
  \]

Both statements use `HasRegularOrbitalDescent`. It asserts equality of
the centralizers under Levi inclusion, positivity of the relative
discriminant, and integrability of the two orbital functions for
compatible quotient measures. The centralizer Haar measures must have
equal pushforwards to the ambient group. The displayed orbital integrals
are unnormalized.

- `UnramifiedSimilitudeNormPairConstantTerm` asserts that the normalized
  constant terms of a spherical `IsNormPair` form a spherical
  `IsLeviNormPair`. The Levi Satake transforms use \(N\cap M'\), its
  volume-one hyperspecial intersection, the half-modulus for the Levi
  Borel, and the same torus and torus Haar measure as the ambient
  transforms. The norm-pair equality compares evaluations at \(\chi\)
  and \(\chi\circ\texttt{D.torusNorm}\) for each unramified character
  \(\chi\).

## Sources

Clozel, *The fundamental lemma for stable base change*, Lemma 2.12,
pp. 267–268, and §6.3, pp. 291–292, gives the reduction of regular orbital
integrals to Levis. His reference [24] is Kottwitz, *Orbital Integrals on
\(\mathrm{GL}_3\)*, whose Lemmas 8.4–8.5, pp. 375–376, give constant-term
compatibility and the twisted descent and Jacobian in that case.
[Clozel 1990](https://doi.org/10.1215/S0012-7094-90-06112-5),
[Kottwitz 1980](https://doi.org/10.2307/2374243).

The descent equalities specialize the parabolic–compact double coset
formulas of Haines, §§4.3–4.4, pp. 22–24, to hyperspecial level. His
§§4.1–4.2, pp. 20–21, describe the Levi norm condition and class
comparison. Equation (3.3.2) and Corollary 3.3.2, pp. 16–17, give
the constant-term compatibility used in the Satake statement. The
upper cyclic products use the cycle norm of Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
Chapter I, §5, pp. 48–49.
[Haines 2009, arXiv v3](https://arxiv.org/abs/0808.3426v3).

Item S9a gives the normalizations and the use of these formulas in
regular stable base change.
[Unitary stable base change fundamental lemma](../../../notes/harmonic-analysis/unitary-stable-base-change-fundamental-lemma.md#s9a-normalized-constant-terms-and-regular-descent-to-levis).

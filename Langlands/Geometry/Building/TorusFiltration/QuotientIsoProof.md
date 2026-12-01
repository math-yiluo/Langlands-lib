# The positive-depth quotient isomorphism for tori

`Langlands.Geometry.Building.minimalCongruentQuotientIso` proves
`MinimalCongruentQuotientIsoStatement.{u}`. Let \(K\) be the maximal unramified
extension of a nonarchimedean local field \(F\), let \(O\) be its valuation ring,
and write \(\kappa\) for the residue field of \(O\). For any \(K\)-torus \(T\) and
\(0<r<s\le r+1\) with \(s\le 2r\), the theorem gives an isomorphism
\[
T(K)_r/T(K)_s \;\simeq\; \bigl(\mathfrak t(K)_r/\mathfrak t(K)_s,+\bigr).
\]
The construction uses a choice of vector group coordinates over \(\kappa\).

## Implemented proof

Let \(N\to M\) be the identity-extending morphism of minimal congruent models of
depths \(s\) and \(r\), and let \(f:N_\kappa\to M_\kappa\) be its special-fibre
map. The special fibres are smooth and geometrically connected. Commutativity
of the generic group gives commutativity of \(M\) and of \(M_\kappa\). The
schematic image \(I\) of \(f\) is a smooth closed normal subgroup scheme of
\(M_\kappa\). The projection \(N_\kappa\to I\) is an fppf quotient and smoothness
descends along it. `affineNormalSubgroupQuotient` gives the affine fppf quotient
\(q:M_\kappa\to Q\) by \(I\). The quotient \(Q\) is smooth, connected and
commutative, and \(q\) is smooth since its kernel \(I\) is smooth.

On \(\kappa\)-points, both \(q\) and the projection to \(I\) are surjective because
\(\kappa\) is algebraically closed. The kernel of \(q\) on points is therefore
the image of \(f\) on points. The first congruence subgroup of \(M\) is
\(T(K)_{r+1}\), which lies in \(T(K)_s\). Henselian reduction in
`pointQuotientEquivSpecialFibreCokernel` identifies the actual point quotient with
\(Q(\kappa)\).

On tangent spaces, `minimalCongruentKernelImage` supplies smoothness of the full
scheme-theoretic kernel of \(f\). The differential of \(N_\kappa\to I\) is thus
surjective, so the kernel of \(dq\) is the image of \(df\). The differential
\(dq\) is surjective by smoothness of \(q\). The Lie filtration shift gives
\(\mathfrak m_O\,\mathfrak t(K)_r=\mathfrak t(K)_{r+1}\subseteq\mathfrak t(K)_s\).
Applying `lieLatticeQuotientEquivSpecialFibreCokernel` and the first isomorphism
theorem for \(dq\) identifies the actual Lie quotient with \(\operatorname{Lie}(Q)\).

With \(p=\operatorname{char}(\kappa)\), `minimalCongruentResiduePower` sends
depth-\(r\) points to depth \(s\) by the \(p\)-th power. Thus \(Q(\kappa)\) is killed
by \(p\). Smoothness makes \(Q\) reduced, so equality of the \(p\)-th power
morphism and the constant identity morphism on all \(\kappa\)-points implies
their equality as scheme morphisms. `perfectFieldExponentVectorGroup` now
identifies \(Q\) with a standard vector group. In those coordinates,
`RelativeRoot.vectorPointLieEquiv` matches a point and a tangent vector with the
same coefficients. Composing with both reduction comparisons gives the stated
group isomorphism.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  Propositions B.10.17 (printed p. 695) and B.10.15 (printed pp. 693–694),
  `kaletha-prasad-2023-bruhat-tits-new-approach`. The additional depth bound
  \(s\le 2r\) is explained in [the statement's paired page](MoyPrasadStatements.md).
- Kaletha and Prasad, *Corrections and additions*, version of 1 November 2024,
  p. 50, Remark B.10.15, `kaletha-prasad-2024-corrections`. The model definitions
  incorporate the corrected filtration formula.
- J. S. Milne, *Algebraic Groups* (2017), Theorem 5.14 and Proposition 5.18 for
  the affine quotient, and Proposition 14.54 (printed p. 297) for the vector
  group of exponent \(p\), `milne-2017-algebraic-groups`.

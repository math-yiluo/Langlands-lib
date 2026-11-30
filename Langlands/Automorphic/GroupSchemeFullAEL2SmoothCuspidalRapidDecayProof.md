# Proof of rapid decay of smooth cuspidal Hilbert vectors

`groupSchemeFullAEL2SmoothCuspidalRapidDecay` proves
`GroupSchemeFullAEL2SmoothCuspidalRapidDecayStatement`. Write \(S\) for
the closed cuspidal subspace `fullAEL2CuspidalSubmodule` of
\(L^2(Q)\), \(Q=A_iG(F)\backslash G(\mathbb A_F)\), and
\(\mathrm{mk}:G(\mathbb A_F)\to Q\) for the quotient map.

## The common cover

The proof first applies `groupSchemeFullAEL2CuspidalConvolutionRapidDecay`,
the proof of `GroupSchemeFullAEL2CuspidalConvolutionRapidDecayStatement`,
to the same data and the same closed embedding \(\rho\). This gives a set
\(\Omega\subset G(\mathbb A_F)^1\) that meets every rational left coset of
the norm-one group. For every integrable adelic test function \(f\) and
every \(\phi\in S\), the convolution \(\psi=f*\phi\) (`rightConvolution`)
is adelically smooth and descends to a continuous function on \(Q\). That
function represents the integrated cuspidal action
`fullAEL2CuspidalIntegratedAction` of \(f\) on \(\phi\). Each derivative
\(D_s\psi\) satisfies \(|D_s\psi|\,H_\rho^m\le B\) on \(\Omega\). The set
\(\Omega\) is chosen before \(f\) and \(\phi\), so it is the set of the
conclusion for every smooth vector.

## Finite expansion of a smooth vector

Let \(\phi\in S\) be smooth for the infinite action and fixed by an open
subgroup \(L\) of the finite adelic points. Let \(\pi\) be the bounded right
action `fullAEL2CuspidalBoundedRightAction` on \(S\). It is a continuous
representation by `fullAEL2CuspidalJointRightAction`. The infinite action
of the statement is \(\pi\) composed with the inclusion of the infinite
adelic group. Likewise, the finite smoothness hypothesis gives
\(\pi(l)\phi=\phi\) for \(l\in L\).

`adelicSmoothVectorFactorization`, the proof of
`AdelicSmoothVectorFactorizationStatement`, applied to \(S\), \(\pi\) and
\(L\), gives finitely many \(w_j\in S\) and integrable adelic test
functions \(k_j\) with
\(\phi=\sum_j\int k_j(g)\,\pi(g)w_j\,dg\) for the Haar measure of
\(G(\mathbb A_F)\). The \(j\)-th term is by definition the integrated
cuspidal action of \(k_j\) on \(w_j\).

## The summed representative

For each \(j\), the convolution decay theorem gives a continuous
\(v_j\) on \(Q\) with \(v_j\circ\mathrm{mk}=\psi_j:=k_j*w_j\). The class
of the \(j\)-th term is almost everywhere \(v_j\). The theorem also gives
smoothness of \(\psi_j\) and the bounds on \(\Omega\). Put
\(v=\sum_j v_j\), so that \(v\circ\mathrm{mk}=\sum_j\psi_j\).

- Representative. The inclusion of \(S\) into \(L^2(Q)\) is linear.
  `Lp.coeFn_fun_finsetSum` and `eventuallyEq_sum` give
  \(\phi=v\) almost everywhere.
- Smoothness. \(v\circ\mathrm{mk}\) is continuous. Under
  `reductive_isPlotSmooth_iff_contMDiff`, plot-smoothness of an infinite
  slice is the same as \(C^\infty\) smoothness on the manifold
  `reductiveChartedSpace`. A finite sum of smooth slices is smooth. The
  intersection \(K=\bigcap_j U_j\) of the finitely many open levels of the
  \(\psi_j\) is open and fixes every \(\psi_j\), hence their sum.
- Constant terms. \(v\) is a continuous representative of the class of
  \(\phi\in S\). The comparison `groupSchemeFullAEL2ContinuousCuspidality`
  puts the pullback `positiveQuotientContinuousPullback` of \(v\) in
  `normalizedParabolicCuspidalSubrepresentation`. So every normalized
  proper constant term of \(v\) vanishes at every point.

## Derivatives of the sum

The private predicate `HasSmoothSlices` says that every finite slice
\(a\mapsto f(\mathrm{pair}(a,b))\) is \(C^\infty\) on the infinite adelic
group. The derivative words are handled by three private lemmas:

- `hasSmoothSlices_direction`. A right-orbit derivative
  `adelicDirectionalValue` keeps this property. On a slice it is the group
  directional derivative (`adelicDirectionalValue_pair`), which preserves
  smoothness (`contMDiff_groupDirectionalValue`).
- `hasSmoothSlices_sum_and_direction`. Induction on a finite set, using
  `groupDirectionalValue_add` on each slice. A finite sum keeps the
  property, and a derivative of the sum is the sum of the derivatives.
- `iteratedDirectionalValue_sum`. Induction on the word \(s\). Every
  \(D_s\psi_j\) has smooth slices, and
  \(D_s\sum_j\psi_j=\sum_jD_s\psi_j\).

For a word \(s\) and an exponent \(m\), let \(B_j\ge0\) be the bounds for
the \(\psi_j\) on \(\Omega\). `one_le_adelicHeight` gives
\(H_\rho\ge1\), so \(H_\rho^m\ge0\). The triangle inequality then bounds
\(|D_s(v\circ\mathrm{mk})|\,H_\rho^m\) by \(\sum_jB_j\) on \(\Omega\).

## Correspondence with the source

The proof follows Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Corollary 9.6.5, printed p. 264 (PDF p. 276).
There a smooth \(\phi\in L^2_{\mathrm{cusp}}([G])^K\) is written by
Theorem 4.2.8 as a finite sum \(\sum_iR(f_i)\phi_i\), and Theorem 9.6.4 is
applied to each term. Here `adelicSmoothVectorFactorization` supplies the
finite expansion and `groupSchemeFullAEL2CuspidalConvolutionRapidDecay`
plays the role of Theorem 9.6.4. The differences with the book are these:

- The test functions are adelic test functions on \(G(\mathbb A_F)\)
  with its Haar measure, not functions on \(A_G\backslash G(\mathbb A_F)\).
  The quotient is by \(A_iG(F)\).
- Getz–Hahn's Definition 9.6.1, printed p. 263 (PDF p. 275), expresses
  rapid decrease through inverse simple-root powers on Siegel sets. The
  Lean theorem bounds each archimedean derivative word on the common
  reduced norm-one cover \(\Omega\). It uses the height built from the
  doubled embedding (6.3), printed p. 158 (PDF p. 172), and the norm
  (6.7)–(6.8), printed p. 161 (PDF p. 175).
- Lemma 9.6.2 on the same page states the estimate
  \(|\phi(x)|\le c\,\|x\|^{-r}\) at every point of
  \(G(\mathbb A_F)^1\). Read with that quantifier, it fails already for
  \(G=\mathbb G_m\) over \(\mathbb Q\). There are no simple roots, so the
  constant function \(1\) is rapidly decreasing by Definition 9.6.1. A
  positive integer \(a\) lies in \(G(\mathbb A_{\mathbb Q})^1\) by the
  product formula and in the identity class of \([G]\). For the identity
  embedding of \(\mathbb G_m\) in \(\mathrm{GL}_1\), the doubled
  embedding gives \(a\) the real factor \(a\) and the finite factors
  \(\prod_pp^{v_p(a)}=a\), so \(\|a\|=a^2\). The estimate would require
  \(1\le c\,a^{-2r}\) for all \(a\). The Lean bound is therefore stated
  only on \(\Omega\). The note
  `notes/automorphic/getz-hahn-cuspidal-source-map.md` gives the
  analogous obstruction for \(\mathrm{SL}_2\).
- The constant-term clause is the vanishing at every point of the
  trivial-character unipotent periods (9.7) of the continuous
  representative, printed p. 243 (PDF p. 255). On that page the book
  defines the cuspidal condition by vanishing of these periods of
  \(R(g)\phi\) for almost every \(g\), and Lemma 9.2.3 restates it
  through the smoothings \(R(f)\phi\).

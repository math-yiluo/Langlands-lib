# Averaging a Harris test function over the compact centre

The module `Langlands.Shimura.PEL.HarrisCentralAverage` makes a test function
covariant under the whole real centre without changing its traces on the
representations with the inverse central character. A `TestFunction σ χ` is
covariant by \(\chi\) only under the positive split central factor
\(A^+=A_G(\mathbb R)^0\), the positive real scalars. The full real centre
\(Z(\mathbb R)\) is \(A^+\) times the compact group
\(Z_1=Z(\mathbb R)\cap G_1\), where \(G_1\) is the norm-one group `normOne`. The
average of \(f\) over \(Z_1\) against \(\chi^{-1}\) is
\[
 \bar f(g)=\int_{Z_1}\chi(z)^{-1}f(zg)\,d\nu(z)
\]
for the probability Haar measure \(\nu\). The average is covariant by
\(\chi\) under the full centre \(Z(\mathbb R)\) and still compactly supported
modulo \(A^+\), hence modulo \(Z(\mathbb R)\). This is the fixed-central-character
convention of the closing remark of Clozel and Delorme's 1985 note (printed
p. 387), which takes functions compactly supported modulo the full centre and
transforming under it by the inverse of the central character. The averaging
itself is a derived construction and does not appear in the note.

## General results

The first part works for a subgroup \(K\) of the real points of any algebra with
involution σ, with a measure \(\nu\) on \(K\) and a character
\(\psi:K\to\mathbb C^\times\). The average is
`centralAverage K ν ψ f g` \(=\int_K\psi(z)^{-1}f(zg)\,d\nu(z)\).

- `centralAverage_mul_of_mem_center`: for \(K\) central, if
  \(f(sg)=af(g)\) for all \(g\), then the average has the same property. The
  proof moves \(s\) past \(z\) and pulls \(a\) out of the integral.
- `centralAverage_mul_self`: for \(K\) central and \(\nu\) left invariant,
  \(\bar f(z_1g)=\psi(z_1)\bar f(g)\) for \(z_1\in K\). Substituting \(z_1z\) for
  \(z\) is `integral_mul_left_eq_self`.
- `isSmoothReal_centralIntegral`: for an algebra \(A\) finite-dimensional over
  \(\mathbb Q\) (`Module.Finite ℚ A`, so that \(\mathbb R\otimes_{\mathbb Q}A\)
  carries its finite-dimensional real topology and linear charts), for \(K\)
  compact, Hausdorff and central, with
  continuous inclusion in the real points, a finite measure \(\nu\) and a
  continuous weight \(w\), the function \(g\mapsto\int_Kw(z)f(zg)\,d\nu(z)\) is
  smooth in the sense of `IsSmoothReal` when \(f\) is. Fix a linear chart \(c\) and
  a point \(g_0\). For every \(z\in K\) smoothness of \(f\) gives an open set
  \(\Omega_z\) and a smooth \(F_z\) with \(f(h)=F_z(c(h))\) for \(c(h)\in\Omega_z\),
  centred at \(g_0z\). Right multiplication by \(z\) is a continuous family of
  linear maps \(R_z\) of the chart, and \(c(gz)=R_z(c(g))\). The tube lemma gives
  open sets \(U_z\ni z\) and \(V_z\ni c(g_0)\) with \(R(U_z\times V_z)\subseteq
  \Omega_z\). Finitely many \(U_{z_i}\) cover \(K\). A partition of unity
  \(\phi_i\) subordinate to them splits the integral into pieces
  \(\int_{\operatorname{tsupp}\phi_i}\phi_i(z)w(z)F_{z_i}(R_z y)\,d\nu(z)\) on
  \(V=\bigcap V_{z_i}\). Each piece is smooth in \(y\) by
  `Langlands.Analysis.compactLinearParameterIntegral`, which differentiates under
  the integral sign over a compact parameter set.
- `hasCompactSupport_centralAverage_normOne`: for \(K\subseteq G_1\) compact,
  the average of a function compactly supported on \(G_1\) is compactly
  supported on \(G_1\). Its support lies in the compact image of
  \(\operatorname{tsupp}f\times K\) under \((h,z)\mapsto z^{-1}h\).

## The Harris group

For the Harris group, `centreNormOneToCentre` and `centreNormOneToNormOne` are
the inclusions of \(Z_1\) in \(Z(\mathbb R)\) and in \(G_1\).

`integral_centralAverage_smul_action` takes a probability measure \(\nu\) on
\(Z_1\), an s-finite left-invariant measure \(\mu\) on \(G_1\), finite on compact sets, and
a representation \(\pi\) with central character \(\chi^{-1}\). It asserts that
\[
 \int_{G_1}\bar f(g)\,\pi(g)x\,d\mu(g)=\int_{G_1}f(g)\,\pi(g)x\,d\mu(g)
\]
for every vector \(x\). Write \(\Phi(g)=f(g)\pi(g)x\). Since
\(\pi(z)=\chi(z)^{-1}\) on \(Z_1\), the integrand on the left is
\(\int_{Z_1}\Phi(zg)\,d\nu(z)\). The function \((g,z)\mapsto\Phi(zg)\) is
continuous and compactly supported on \(G_1\times Z_1\), hence integrable. Fubini
(`integral_integral_swap`) and left invariance of \(\mu\) give
\(\int_{Z_1}\int_{G_1}\Phi\,d\mu\,d\nu\), which is the right side because \(\nu\)
has mass one.

`exists_centrallyCovariant_average` is the main result. For a continuous
character \(\chi\) of \(Z(\mathbb R)\) and a `TestFunction σ χ` \(f\), there is a
`TestFunction σ χ` \(f'\) with `IsCentrallyCovariant D f'`. For every Haar
measure \(\mu\) on \(G_1\), every representation \(\pi\) with central character
\(\chi^{-1}\) and every \(c\in\mathbb C\), \(f'\) has trace \(c\) on \(\pi\) exactly
when \(f\) has. The function \(f'\) is \(\bar f\) for the normalized Haar
measure \(\nu\) of the compact group \(Z_1\) (`compactSpace_centreNormOne`):

- smoothness is `isSmoothReal_centralIntegral` with the continuous weight
  \(\chi^{-1}\), compact support on \(G_1\) is
  `hasCompactSupport_centralAverage_normOne`, and covariance under \(A^+\) is
  `centralAverage_mul_of_mem_center`;
- for \(z\in Z(\mathbb R)\), `scalarPoint_mul_normalized` writes \(z\) as a
  positive scalar \(s\) times an element \(z_1\) of \(Z_1\). Covariance under
  \(s\) and `centralAverage_mul_self` for \(z_1\) give
  \(\bar f(zg)=\chi(z)\bar f(g)\);
- by `integral_centralAverage_smul_action`, \(f'\) and \(f\) have the same
  integrated operator `RealRepresentation.integratedTestFunction`. Both trace
  assertions are statements about that operator
  (`hasTrace_iff_integratedTestFunction`).

Averaging is linear in \(f\) and, because \(Z_1\) is central, commutes with
every left translation: the translate \(g\mapsto\bar f(k^{-1}g)\) is the average of
\(g\mapsto f(k^{-1}g)\). The left translates of \(\bar f\) therefore span the
image, under this linear map, of the span of the left translates of \(f\), so
averaging preserves finiteness under left \(K_\infty\)-translations. The module
does not formalize this fact, and the reduction in
`Langlands.Shimura.PEL.HarrisPseudoCoefficientExistenceReduction` does not use
it.

## Source

L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
`clozel-delorme-1985-pseudo-coefficients`, closing remark on printed p. 387. For
a group whose full centre \(C\) is noncompact but which has representations
square-integrable modulo \(C\), it states the analogue of part (ii) of
Théorème 1.2 (Euler–Poincaré functions) for representations with a fixed
central character \(\chi\): the function is taken compactly supported modulo
\(C\) and transforming under \(C\) by \(\chi^{-1}\).
[Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)

# Proof of the real height and projection formulas

The theorem `realHeightProjection` proves `RealHeightProjectionStatement`
of `Langlands.Stabilization.Local.WeightedReal.RealHeightProjection`. That
statement collects the facts about heights behind the cutoffs of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.2–3, pp. 473–474. On p. 473 a cutoff
\(b_{\tilde G}\) on \(\mathcal A_{\tilde G}\) is chosen equal to one on the
projection of the support of a cutoff \(b\) on
\(\mathcal A_{\tilde M}\). On p. 474 the cutoff is equal to one on a
neighborhood of the image under \(H_{\tilde G}\) of a support. Here the
height in the coordinates of invariant rational characters
\(\chi_1,\dots,\chi_n\) with base point values \(a\) is
\[
  H_G(g)_i = a_i + \log|\chi_i(g)| ,
\]
which is `realHeight χ a`. The proof uses scalar functions only and
introduces no measure normalization.

## Smoothness

`contMDiff_realHeight` proves the first conjunct. By
`continuous_rationalCharacterEval`, each rational character gives a
continuous homomorphism \(\rho\) from the real points to the units
\(\mathbb R^\times\). The real points are Hausdorff by
`rationalPoint_t2Space`, and locally compact because they have charts
in a finite-dimensional real vector space. With Haar measure on this
Lie group, `finiteDimensionalUnitHomSmooth` (the proof of
`FiniteDimensionalUnitHomSmoothStatement`) shows that \(\rho\) is smooth
into the units of the real Banach algebra \(\mathbb R\). Composing with
the inclusion of the units, the real value \(\rho(g)\) is smooth and
nowhere zero. Lean rewrites \(\log|t|\) as \(\log t\) by
`Real.log_abs`; Mathlib's logarithm is smooth away from zero
(`Real.contDiffAt_log`), so each coordinate \(a_i+\log|\chi_i(g)|\)
is smooth. The coordinates assemble into a smooth map to
\(\mathbb R^n\) by `contMDiff_pi_module_iff`.

## The projection formula in translated charts

`realHeight_map` proves the projection formula. Let \(j:M\to G\) be a
morphism of group schemes over \(\mathbb R\), \(y\) an ambient real point,
\(\psi_1,\dots,\psi_m\) invariant characters of \(M\) with base point
values \(v\), and suppose
\(j^*\chi_i=\sum_k R_{ik}\psi_k\) in the additive group of characters.
For a fixed real point \(x\) of \(M\), the private map `logEval x`
sends a character \(c\) to \(\log c(x)\). It is an additive
homomorphism on the character group, because evaluation turns sums of
characters into products and the logarithm turns products of nonzero
reals into sums. Applying it to the restriction relation and using
`rationalCharacterEval_characterRestrict` gives
\[
  \log|\chi_i(j(x))| = \sum_k R_{ik}\log|\psi_k(x)| .
\]
Since \(\chi_i(j(x)y)=\chi_i(j(x))\chi_i(y)\), one gets
\[
  H_G(j(x)y)_i = H_G(y)_i + \sum_k R_{ik}\bigl(H_M(x)_k - v_k\bigr),
\]
where the base point offsets \(v_k\) cancel against those in
\(H_M(x)_k=v_k+\log|\psi_k(x)|\). The right side is
`projectRealHeight R (realHeight χ a y) v (realHeight ψ v x)`.

## Existence of the cutoffs

In `realHeightProjection`, the affine map
\(P=\)`projectRealHeight R (realHeight χ a y) v` is continuous
(`fun_prop`). For a compact set \(K\subseteq\mathbb R^m\), the image
\(P(K)\) is compact. Mathlib's `exists_compact_superset` gives a compact
\(L\) whose interior contains \(P(K)\). Then `exists_height_cutoff_on`
from `Langlands.Stabilization.Local.WeightedReal.CutoffExtensionProof`
gives a smooth compactly supported test function \(c\) on
\(\mathbb R^n\) equal to one on \(L\). Since the interior of \(L\) is a
neighborhood of each \(P(Y)\), \(Y\in K\), the function \(c\) equals one
on a neighborhood of every point of \(P(K)\).

For the last conjunct, take a test function \(b\) on \(\mathbb R^m\)
and apply the previous step to its topological support, which is
compact. At a point \(x\) where \(b(H_M(x))=0\), both sides of
\[
  c\bigl(H_G(j(x)y)\bigr)\,b\bigl(H_M(x)\bigr)=b\bigl(H_M(x)\bigr)
\]
vanish. Otherwise \(H_M(x)\) lies in the support of \(b\). By the
projection formula, \(H_G(j(x)y)=P(H_M(x))\), where \(c\) equals one.

# Limits of the inverses of \(\sigma_j - 1\) along a twisted torus

Let \(\mathfrak g\) be a finite-dimensional complex Lie algebra, let
\(\mathfrak h\) be a split Cartan subalgebra, and let \(\mathfrak q\)
(`rootSubmodule H`) be the sum of the weight spaces
\(\mathfrak g_\chi\) for \(\chi \ne 0\). Let \(\sigma\) be an
automorphism of \(\mathfrak g\) with \(\sigma(\mathfrak h) \subseteq
\mathfrak h\), and let \(T\chi = \chi \circ \sigma^{-1}\)
(`transportChar`), so that \(\sigma(\mathfrak g_\chi) \subseteq
\mathfrak g_{T\chi}\). Let \(X_j \in \mathfrak h\) be fixed by
\(\sigma\), and let \(\tau_j\) be an automorphism acting on each
\(\mathfrak g_\chi\) by \(e^{\chi(X_j)}\) (`IsWeightExponential`). Put
\(\sigma_j = \tau_j \circ \sigma\) (`σ.trans (τ j)`), assume that each
\(\sigma_j\) is a regular twist (`IsRegularTwist`: it normalizes
\(\mathfrak h\) and its fixed vectors lie in \(\mathfrak h\)), and let
\(C_j \in \operatorname{End}(\mathfrak q)\) satisfy
\((\sigma_j - 1) C_j = 1\) on \(\mathfrak q\).

The module proves that the \(C_j\) converge when \(\operatorname{Re}
\chi(X_j) \to \infty\) for the roots \(\chi\) positive at a real-regular
element \(X_0\). This is the convergence step in the proof of the decay
statement of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, IX.1.5, Lemma (ii). Convergence is weak convergence
(`WeakTendsto`, from `Langlands.Algebra.PolynomialFamilyLimits`): it is
tested against linear forms.

## Preliminaries

- `mem_rootSubmodule_of_mem_weightSpace`: a weight vector of a nonzero
  weight lies in \(\mathfrak q\).
- `eq_of_twist_sub_eq`: for a regular twist \(\sigma'\), the map
  \(\sigma' - 1\) is injective on \(\mathfrak q\). If
  \(\sigma' v - v = \sigma' w - w\), then \(v - w\) is fixed by
  \(\sigma'\), so it lies in \(\mathfrak h\). It also lies in
  \(\mathfrak q\), and \(\mathfrak h \cap \mathfrak q = 0\)
  (`rootSubmodule_isCompl`).
- `transportChar_apply_of_fixed`, `iterate_transportChar_apply_of_fixed`:
  \((T^k \chi)(Z) = \chi(Z)\) when \(\sigma Z = Z\).
- `transportChar_injective`, `iterate_transportChar_ne_zero`,
  `iterate_mem_weightSpace`, `iterate_ne_zero`: \(T\) is injective,
  \(T^k\) maps nonzero characters to nonzero characters, \(\sigma^k\) maps
  \(\mathfrak g_\chi\) into \(\mathfrak g_{T^k\chi}\), and \(\sigma^k\)
  is injective.

## Periodicity on a root

- `exists_iterate_transportChar_eq`: for every \(\chi\) with
  \(\mathfrak g_\chi \ne 0\) there is \(m > 0\) with \(T^m \chi = \chi\).
  All \(T^k \chi\) have nonzero weight spaces, and a weight basis of
  \(\mathfrak g\) (`WeightBasis`) has finitely many indices, so
  \(T^p \chi = T^q \chi\) for some \(p < q\). Since \(T\) is injective,
  \(T^{q-p} \chi = \chi\).
- `exists_iterate_eq_smul`: if moreover \(\chi \ne 0\), then
  \(\sigma^m\) maps the line \(\mathfrak g_\chi\) (of dimension one,
  `IsSplitCartan.finrank_weightSpace`) to itself, so \(\sigma^m x = c x\)
  for some \(c \ne 0\) and every \(x \in \mathfrak g_\chi\).

## The basic identity

`iterate_twist_apply`: since \(\sigma^{k+1} x \in
\mathfrak g_{T^{k+1}\chi}\) and \((T^{k+1}\chi)(X) = \chi(X)\) for
\(X\) fixed by \(\sigma\), the torus element acts on it by
\(e = e^{\chi(X)}\).

`twist_inverse_smul_eq_sum`: let \(x \in \mathfrak g_\chi\) with
\(\chi \ne 0\), \(T^m\chi = \chi\) and \(\sigma^m x = c x\), and let
\(C\) invert \(\sigma' - 1\) on \(\mathfrak q\) for
\(\sigma' = \tau \circ \sigma\). Then
\[
  (e^m c - 1)\, C x = \sum_{k < m} e^k \sigma^k x .
\]
Both sides lie in \(\mathfrak q\), so by `eq_of_twist_sub_eq` it is
enough to compare their images under \(\sigma' - 1\). The left side
gives \((e^m c - 1) x\). On the right,
\(\sigma'(e^k \sigma^k x) = e^{k+1} \sigma^{k+1} x\), so the sum
telescopes to \(e^m \sigma^m x - x = (e^m c - 1) x\).

## Limits on root vectors

Fix a root \(\chi\) and \(x \in \mathfrak g_\chi\), with \(m\) and \(c\)
as above, and write \(e_j = e^{\chi(X_j)}\).

- `weakTendsto_twistInverse_of_pos`: if \(\operatorname{Re}\chi(X_j)
  \to \infty\), then \(C_j x \to 0\). Put
  \(w_j = e^{-\chi(X_j)} \to 0\) and multiply the basic identity by
  \(w_j^m\): \((c - w_j^m)\, C_j x = \sum_{k<m} w_j^{m-k} \sigma^k x\).
  Eventually \(c - w_j^m \ne 0\), and every coefficient
  \((c - w_j^m)^{-1} w_j^{m-k}\) tends to \(0\) because \(m - k > 0\).
- `weakTendsto_twistInverse_of_neg`: if \(\operatorname{Re}\chi(X_j)
  \to -\infty\), then \(C_j x \to -x\). Here \(e_j \to 0\), so
  \(e_j^m c - 1 \to -1\); eventually it is nonzero, and the coefficient
  \((e_j^m c - 1)^{-1} e_j^k\) tends to \(-1\) for \(k = 0\) and to
  \(0\) for \(k > 0\).
- `tendsto_exp_of_tendsto_re_atBot`: \(e^{z_j} \to 0\) when
  \(\operatorname{Re} z_j \to -\infty\).

## The limit endomorphism

`exists_weakLimit_twistInverse`: let \(X_0\) be real-regular
(`IsRealRegular`: \(\operatorname{Re}\chi(X_0) \ne 0\) for every root),
and assume \(\operatorname{Re}\chi(X_j) \to \infty\) for every root
\(\chi\) (`cartanRoots`) with \(\operatorname{Re}\chi(X_0) > 0\). Then
there is \(C_\infty \in \operatorname{End}(\mathfrak q)\) with
\(C_j \to C_\infty\) weakly, and \(\rho_j \circ C_\infty \to 0\) weakly
for every family \(\rho_j \in \operatorname{End}(\mathfrak q)\) that
restricts \(\tau_j\) to \(\mathfrak q\).

For a root vector \(x \in \mathfrak g_\chi\) there are two cases.

- If \(\operatorname{Re}\chi(X_0) > 0\), then \(C_j x \to 0\), and the
  limit \(0\) is killed by every \(\rho_j\).
- If \(\operatorname{Re}\chi(X_0) < 0\), then \(-\chi\) is a root
  (`WeightBasis.exists_neg`) with \(\operatorname{Re}(-\chi)(X_0) > 0\),
  so \(\operatorname{Re}\chi(X_j) \to -\infty\). Then \(C_j x \to -x\),
  and \(\rho_j(-x) = -e^{\chi(X_j)} x \to 0\).

The vectors \(z \in \mathfrak q\) for which \(C_j z\) has a weak limit
\(y\) with \(\rho_j y \to 0\) for every such \(\rho\) form a subspace.
It contains every root vector, so it is all of \(\mathfrak q\). Choosing
the limit \(C_\infty z\) for each \(z\) gives a linear map, because weak
limits are unique (`WeakTendsto.unique`). Finally
`weakTendsto_of_forall_apply` turns pointwise weak convergence into weak
convergence in \(\operatorname{End}(\mathfrak q)\).

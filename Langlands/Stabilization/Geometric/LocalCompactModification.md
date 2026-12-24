# The compact modification of the local maps of Arthur III §3

Source: J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §3: the proof of Proposition 3.1, pp. 32–33 (the ordinary
case) and p. 37 (the stable case), and Corollary 3.2, (3.8)–(3.9),
pp. 38–39 (`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`).
The labels [A1] and [A12] below are those of Arthur's bibliography.

To pass from local representatives near each class to a single function
\(\varepsilon_M(f_v)\) in \(I_{ac}(M_v,\zeta_v)\), Arthur uses the
supplementary forms of [A1, Lemma 4.8] and their endoscopic and stable
analogues of [A12]. For a strongly \(G\)-regular \(\gamma_v\),

\[
I_M(\gamma_v,f_v)=\widehat I_M(\gamma_v,f_v)
 -\sum_{L\in\mathcal L^0(M)}\widehat I^L_M\bigl(\gamma_v,\theta_L(f_v)\bigr),
\]

and similarly for \(I^{\mathcal E}_M\) with \(\widehat I^{\mathcal E}_M\),
\(\widehat I^{L,\mathcal E}_M\) and \(\theta^{\mathcal E}_L\). The induction
hypothesis (1.2) gives \(\widehat I^{L,\mathcal E}_M=\widehat I^L_M\) for
\(L\ne G\). For \(L\ne M\), (1.3) and [A12] give
\(\theta^{\mathcal E}_L(f_v)=\theta_L(f_v)\). Hence

\[
I^{\mathcal E}_M(\gamma_v,f_v)-I_M(\gamma_v,f_v)
=\widehat\varepsilon_M(f_v,\gamma_v)
 -\bigl(\theta^{\mathcal E}_M(f_v,\gamma_v)-\theta_M(f_v,\gamma_v)\bigr),
\qquad
\widehat\varepsilon_M(f_v,\gamma_v)
=\widehat I^{\mathcal E}_M(\gamma_v,f_v)-\widehat I_M(\gamma_v,f_v).
\]

The function \(\widehat\varepsilon_M(f_v,\cdot)\) has bounded support
([A1, Lemma 4.4] and [A12]), and (3.8) is
\(\varepsilon_M(f_v)=\widehat\varepsilon_M(f_v)
-(\theta^{\mathcal E}_M(f_v)-\theta_M(f_v))\). The stable case on p. 37 is
parallel. There

\[
S^G_M(M'_v,\gamma'_v,f_v)=\widehat S^G_M(M'_v,\gamma'_v,f_v)
 -\sum_{L\in\mathcal L^0(M)}\ \sum_{L'\in\mathcal E_{M'}(L)}
 \iota_{M'}(L,L')\,\widehat S^{\widetilde L'}_{\widetilde M'}
 \bigl(\gamma'_v,\theta_L(L'_v,f_v)\bigr).
\]

For \(L\ne M\), (1.3) and [A12] give \(\theta_L(L'_v,f_v)=0\) if
\(L'\ne L\), and show that \(\theta_L(L_v,f_v)\) depends only on
\(f^G_v\). The datum \(L'=L\) occurs only if \(M'=M\), and then
\(f^G_v=0\). Hence
\(S^G_M(M'_v,\gamma'_v,f_v)=\widehat\varepsilon_{M'}(f_v,\gamma'_v)
-\theta_M(M'_v,f_v,\gamma'_v)\), with
\(\widehat\varepsilon_{M'}(f_v,\gamma'_v)=\widehat S^G_M(M'_v,\gamma'_v,f_v)\)
of bounded support, and (3.9) is
\(\varepsilon_{M'}(f_v)=\widehat\varepsilon_{M'}(f_v)-\theta_M(M'_v,f_v)\).

This module proves these deductions. The decompositions, the induction
hypotheses, the properties of the maps \(\theta\) and the bounded
supports are hypotheses. It then combines the deductions with
`centralEpsilon_construction` of
`Langlands.Stabilization.Geometric.LocalCentralEpsilon`.

## Conventions

In the decompositions the term of \(L=M\) is written separately: it is the
orbital integral (in the stable case the stable orbital integral) at
\(\gamma_v\) of the almost compact class \(\theta_M(f_v)\), that is,
`ev x (θM f)` for an evaluation `ev : X → Q →ₗ[ℂ] ℂ` on a space of
classes `Q`. The finite type `Λ` lists the Levi subgroups
\(L\in\mathcal L^0(M)\) other than \(M\). In the stable case `E L` lists
the data \(L'\in\mathcal E_{M'}(L)\), `weight` the coefficients
\(\iota_{M'}(L,L')\), and `IsLevi L L'` marks \(L'=L\). The stable image
\(f_v\mapsto f^G_v\) is the linear map `stab`.

## Results

- `compactModification_eq`: from the decompositions `hI`, `hIE` of `I` and
  `IE`, the equality `hL` of the lower supplementary forms (1.2) and
  `hθ : θE L f = θ L f` for \(L\ne M\), the regular difference plus the
  orbital integral of `θME f - θM f` is `IhatE f x - Ihat f x`.
- `stableCompactModification_eq`: from the decomposition `hS` of the stable
  regular values `Sr`, the vanishing `hθ : θ L e = 0` for `¬ IsLevi L e`,
  the factorization `hθL` of `θ L e` through `stab` for `IsLevi L e`, and
  `stab f = 0` whenever some `IsLevi L e` holds, the stable regular value
  plus the stable orbital integral of `θM f` is `Shat f x`.
- `bounded_of_compactModification`: if the corrected values
  `Φ f x + ev x (κ f)` are values `D f x` that vanish at the classes
  outside a compact set, then the corrected values do too. This is the
  hypothesis `bounded` of `centralEpsilon_construction`.
- `centralEpsilon_compactModification`: the inputs of
  `centralEpsilon_construction`, with `bounded` replaced by values `Dc` of
  the supplementary forms with `Φ f i + eval i (κ f) = Dc f i` and of
  bounded support. It gives the conclusions of that theorem, and moreover
  for every `ε` with the prescribed regular values and every test `f`, a
  class `c` of the tests with compact support modulo the center such that
  `ε f = centralCompactToCentral O hZ hS c - κ f` and the orbital integrals
  of `centralCompactToCentral O hZ hS c` are the values `Dc f`. This is
  the form (3.8)–(3.9) of the construction, with
  \(\widehat\varepsilon\) the image of `c`.
- `OrdinaryCompactModification X H Q ev` bundles the inputs of
  `compactModification_eq`: the index `Λ`, the test spaces `QL`, the forms
  `I`, `IE`, `Ihat`, `IhatE`, `IL`, `ILE`, the maps `θ`, `θE`, the linear
  maps `θM`, `θME`, and the fields `decomp`, `decompE`, `lower` ((1.2))
  and `theta` (\(\theta^{\mathcal E}_L=\theta_L\) for \(L\ne M\)). Its
  `correction` is `θME - θM` and its `supplementary` is
  `fun f x => IhatE f x - Ihat f x`, the function
  \(\widehat\varepsilon_M(f_v,\cdot)\). `add_eval_correction` is
  `compactModification_eq` for these data.
- `StableCompactModification X H Q ev` bundles the inputs of
  `stableCompactModification_eq`: the stable image `stab : H →ₗ[ℂ] SH`,
  the indices `Λ` and `E L`, the test spaces `QL L L'`, the forms `Sr`,
  `Shat`, the coefficients `weight`, the forms `SL`, the maps `θ`, the
  linear map `θM`, the predicate `IsLevi`, and the fields `decomp`,
  `vanish` (\(\theta_L(L',\cdot)=0\) for \(L'\ne L\)) and `factor`
  (\(\theta_L(L,\cdot)\) factors through `stab`). A test `f` is
  `Admissible` if `stab f = 0` whenever some `IsLevi L L'` holds, that is,
  \(f^G_v=0\) if \(M'=M\). `add_eval_θM` is
  `stableCompactModification_eq` for these data and an admissible test.
- `centralEpsilon_ordinaryCompactModification` specializes
  `centralEpsilon_compactModification` to ordinary data `m` with
  `Φ f = m.IE f - m.I f`, `κ = m.correction` and `Dc = m.supplementary`,
  assuming the bounded support of `m.supplementary f`. This is
  Proposition 3.1(a) with (3.8) at a place.
- `centralEpsilon_stableCompactModification` specializes it to stable data
  `m` with `Φ f = m.Sr f` on a space of admissible tests, `κ = m.θM` and
  `Dc = m.Shat`, assuming the bounded support of `m.Shat f`. This is
  Proposition 3.1(b), (b′) with (3.9) at a place.

## Scope

The module does not prove the decompositions of [A1, Lemma 4.8] and [A12],
the induction hypotheses (1.2) and (1.3), the properties of the maps
\(\theta\) that Arthur takes from [A12], or the bounded support of the
supplementary forms ([A1, Lemma 4.4], [A12]). The inputs `δ` and
`expansion` of `centralEpsilon_construction` are those of the germ
expansions, as in `Langlands.Stabilization.Geometric.LocalCentralCancellation`.

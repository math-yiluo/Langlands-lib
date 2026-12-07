# Values of the shell integrals of a simple intertwiner

Let \(I\) be a convergent simple intertwiner from a principal series character \(P\)
of the cover of \(\mathrm{GL}_{r+1}(F)\) to its twist by a simple transposition \(s_i\).
The module `Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTranspose` writes its
transpose on the evaluation at a torus coordinate \(b\) as a combination of the shell
integrals
\[
S_k=\texttt{kpSimpleShellIntegral hn P ψ i hg μF b v k}
=\int_{\operatorname{ord} t=k}\psi(t^{-1})\,\Phi(t)\,d\mu_F(t),
\]
of orders \(k=1\) and \(k=0,-1,\dots,-(n-1)\). Here \(\Phi\) is the shell function
`kpSimpleShellFunction hn P i hg b v`. This file evaluates these integrals, when \(\Phi\)
transforms under the units by a character of the residue field \(\mathbb F_q\). The order-one shell
is a Gauss sum of \(\mathbb F_q\), and each shell of order \(k\le 0\) is a character sum, which
vanishes unless the character is trivial. Kazhdan and Patterson's proof of Lemma I.3.3 of
*Metaplectic forms* (Section I.3, proof on printed pp. 81–83) splits the rank-one integral by
the absolute value of the variable and evaluates the terms with \(|z|=q\) and those with
\(|z|\le 1\) separately. This file carries out that evaluation for the shells above.

Throughout, \(\varpi\) is the uniformizer `LocalField.uniformizer F`, \(\mathbb F_q\) is the
residue field `𝓀[F]`, and \(\tilde a\) = `residueLift a` is the chosen lift of
\(a\in\mathbb F_q\) to the valuation ring (module
`Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals`).

## Residual characters

- `le_ord_mul_inv_sub_one_of_residue_eq`: if \(x,y\) in the valuation ring have the same
  residue and \(\operatorname{ord} y=0\), then \(\operatorname{ord}(xy^{-1}-1)\ge 1\), since
  \(xy^{-1}-1=(x-y)y^{-1}\).
- `residueLiftUnit a` is \(\tilde a\) as a unit of \(F\), for \(a\in\mathbb F_q^\times\);
  `residueLiftUnit_val` gives its value. `le_ord_residueLiftUnit_one_sub_one` and
  `le_ord_residueLiftUnit_mul_sub_one` say that \(\tilde 1\) and
  \(\widetilde{ab}\,(\tilde a\tilde b)^{-1}\) are principal units, that is,
  \(\operatorname{ord}(u-1)\ge 1\).
- `residueMulChar ξ hξ`: for a character \(\xi\colon F^\times\to\mathbb C^\times\)
  that is trivial on the principal units (hypothesis `hξ`), the multiplicative character
  of \(\mathbb F_q\) with value \(\xi(\tilde a)\) at \(a\in\mathbb F_q^\times\), and \(0\) at \(0\).
  It is built with `MulChar.ofUnitHom`. Multiplicativity holds because
  \(\widetilde{ab}\) and \(\tilde a\tilde b\) differ by a principal unit. `residueMulChar_apply`
  gives its value on units.
- `apply_mul_residueLift_eq_residueMulChar`: if a function \(f\) on \(F\) satisfies
  \(f(tu)=\xi(u)f(t)\) for every \(u\) with \(\operatorname{ord}u=0\), then
  \(f(t\tilde a)=\chi(a)f(t)\) for every \(a\in\mathbb F_q^\times\), with \(\chi\) =
  `residueMulChar ξ hξ`. This is the form of hypothesis that the shell evaluations below use.

## Gauss sums

`gaussSum_residueAddChar_ne_zero`: let \(\psi\) be an additive character of \(F\) that is trivial
on the valuation ring and nontrivial at some \(y\) with \(\operatorname{ord}y\ge -1\). Let
\(\psi_{\mathbb F_q}\) = `residueAddChar ψ hψ0` be its residual character
\(a\mapsto\psi(\varpi^{-1}\tilde a)\), which is nontrivial (`residueAddChar_ne_one`). Then every
Gauss sum \(g(\chi,\psi_{\mathbb F_q})\) (Mathlib's `gaussSum`) is nonzero. For the trivial
\(\chi\) it equals \(-1\) (`gaussSum_one_left`). For a nontrivial \(\chi\), Mathlib's
`gaussSum_ne_zero_of_nontrivial` applies, since a nontrivial additive character of a field is
primitive (`AddChar.IsPrimitive.of_ne_one`).

## The unit law

`kpSimpleShellUnits_mul_of_eigen` and `kpSimpleShellFunction_mul_of_eigen`: suppose that the
cocycle on the torus is the pairing `torusPairing H c` and that \(H\) is skew
(\(H(b,a)=H(a,b)^{-1}\)). Let \(x\) be an element of the covered torus with coordinate \(u\) at
position \(i\) and \(1\) elsewhere. Suppose \(\tau_P(x)v=\alpha v\) with \(\alpha\ne0\) and
\(\tau_P(g^{-1}xg)v=\beta v\), where \(g^{-1}xg\) is `torusPermutationConj σ hg x`. Then for
\(t\ne 0\)
\[
\Phi(tu)=|u|^{-1}\,\alpha^{-1}\beta\,\varepsilon\bigl(H(-t^{-1},u)\bigr)^{-1}\,\Phi(t).
\]
Here `kpSimpleShellUnits_eq` writes \(\Phi(t)=|t|^{-1}\,(\tau_P(\gamma_t)v)(b')\) on units, with
\(b'\) = `torusPermutationConj σ hg b`. The unit law
`KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_mul_left` (module
`Langlands.Covering.KazhdanPatterson.KPWhittakerShellFunction`) gives
\(\tau_P(\gamma_{ut})v=\alpha^{-1}\beta\,\varepsilon(H(-t^{-1},u))^{-1}\tau_P(\gamma_t)v\). The
factor \(|u|^{-1}\) is the ratio \(|(ut)^{-1}|/|t^{-1}|\).

## The shell values

The theorems of this section assume the hypotheses of `kpSimpleShellFunction_one_add_mul`
(module `Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellSum`): the cocycle on the
torus is `torusPairing H c`, \(|n|=1\), and the root power character at \((i+1,i)\) is trivial
on the elements of absolute value one. They also assume that \(\mu_F\) is an additive Haar
measure and that \(\psi\) is trivial on the valuation ring.

- `kpSimpleShellFunction_add_of_mem_ordShell`: \(\Phi(t+y)=\Phi(t)\) when
  \(\operatorname{ord}t=k\) and \(\operatorname{ord}y\ge k+1\). Indeed
  \(t+y=(1+yt^{-1})\,t\) with \(\operatorname{ord}(yt^{-1})\ge1\), and
  `kpSimpleShellFunction_one_add_mul` applies.
- `kpSimpleShellIntegral_one_eq_gaussSum`: if
  \(\Phi(\varpi\tilde a)=\chi(a)\Phi(\varpi)\) for all \(a\in\mathbb F_q^\times\) and a
  multiplicative character \(\chi\) of \(\mathbb F_q\), then
  \[
  S_1=\mu_F(\mathfrak p^2)\;g(\chi^{-1},\psi_{\mathbb F_q})\;\Phi(\varpi),
  \]
  where \(\mu_F(\mathfrak p^2)\) is the real measure `μF.real (FML.lattice F 2)`. The proof is
  `setIntegral_ordShell_one_eq_gaussSum` (module
  `Langlands.Covering.KazhdanPatterson.KPTameShellIntegrals`), applied with the invariance above.
- `kpSimpleShellIntegral_of_nonpos`: for \(k\le 0\), if
  \(\Phi(\varpi^k\tilde a)=\chi(a)\Phi(\varpi^k)\) for all \(a\in\mathbb F_q^\times\), then
  \[
  S_k=\mu_F(\mathfrak p^{k+1})\Bigl(\sum_{a\in\mathbb F_q}\chi(a)\Bigr)\Phi(\varpi^k).
  \]
  The proof is `setIntegral_ordShell_of_nonpos` (same module). On these shells
  \(\psi(t^{-1})=1\).
- `kpSimpleShellIntegral_of_nonpos_eq_zero`: under the same hypotheses with \(\chi\ne 1\),
  \(S_k=0\), by `MulChar.sum_eq_zero_of_ne_one`.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
Section I.3, Lemma I.3.3 (printed pp. 77–78) and its proof (printed pp. 81–83; PDF page =
printed page − 33). Literature ID `kazhdan-patterson-1984-metaplectic-forms`. The file follows
the decomposition of the rank-one integral by the absolute value of the root coordinate. It
evaluates the pieces with the residual Gauss sum and with the orthogonality of characters of
the residue field.

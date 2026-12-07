# Shell integrals of a simple intertwiner when the inducing subgroup contains the units

Let \(P\) be a principal series character of the cover of \(\mathrm{GL}_{r+1}(F)\), with
inducing subgroup \(\Omega\) of the covered torus \(\tilde T\) and character \(\omega\) of
\(\Omega\), and let \(g\) be a lift of the simple transposition \(s_i\). The module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellValues` evaluates the shell
integrals
\[
S_k=\texttt{kpSimpleShellIntegral hn P ψ i hg μF b v k}
=\int_{\operatorname{ord} t=k}\psi(t^{-1})\,\Phi(t)\,d\mu_F(t)
\]
of the shell function \(\Phi\) = `kpSimpleShellFunction hn P i hg b v`, under the hypothesis
that \(\Phi(t\tilde a)=\chi(a)\Phi(t)\) for a multiplicative character \(\chi\) of the residue
field \(\mathbb F_q\). There, the unit law that gives this hypothesis is proved for joint
eigenvectors \(v\) of two torus elements. This file proves the unit law for **every** vector
\(v\), when \(\Omega\) contains suitable lifts of the diagonal units, and identifies \(\chi\): it is
the residual character of \(u\mapsto\varepsilon(H(a,u))\) for an explicit \(a\in F^\times\), where
\(H\) is the bimultiplicative pairing that describes the cocycle on the torus. The shell values
of `KPWhittakerSimpleShellValues` then hold with this \(\chi\).

This is the computation in Kazhdan and Patterson's proof of Lemma I.3.3 of *Metaplectic forms*
(Section I.3; the lemma is stated on printed pp. 77–78 and proved on pp. 80–85). On p. 83 the
rank-one integral is split by the absolute value of the variable. On p. 84 the units act on each
piece through the order-\(n\) Hilbert symbol composed with \(\varepsilon\); this produces the Gauss
sum of \(\mathbb F_q\) on the shell \(|z|=q\) and, by averaging over the units, the divisibility
test that selects the surviving terms with \(|z|\le 1\).

Notation: \(\varpi\) is `LocalField.uniformizer F`, \(\mathbb F_q\) is `𝓀[F]`,
\(\tilde a\) = `residueLift a` is the chosen lift of \(a\in\mathbb F_q\), \(\iota\) is the inclusion of
the coefficients \(\mu_n\) into \(\tilde T\), and \(b_j\) is coordinate \(j\) of
`torusUnits σ b`. The cocycle hypotheses are those of
`Langlands.Covering.KazhdanPatterson.KPWhittakerShellFunction`: `hσ` says that the cocycle on the
diagonal torus is `torusPairing H c`, and `hskew` says that \(H(b,a)=H(a,b)^{-1}\).

## Group identity

`mul_conj_eq_commutator_mul`: in any group, if \(x'\) commutes with
\([b\gamma,x^{-1}]\), then
\[
b\,(x'\gamma x^{-1})=[b,x']\,[b\gamma,x^{-1}]\,(x'x^{-1})\,(b\gamma),
\]
with \([y,z]=yzy^{-1}z^{-1}\) (Mathlib's `commutatorElement`). It is checked with `group` after
moving \(x'\) past the commutator.

## The residual character of a Hilbert-type pairing

- `eq_one_of_le_ord_sub_one hn hn1 hA φ hu`: if \(|n|=1\), every homomorphism
  \(\varphi\colon F^\times\to\mu_n(F)\) is trivial on the principal units
  (\(\operatorname{ord}(u-1)\ge 1\)). Such a unit is an \(n\)-th power by Hensel's lemma
  (`exists_pow_eq_one_add`), and \(\varphi\) kills \(n\)-th powers since \(\mu_n\) has exponent
  \(n\) (hypothesis `hA`).
- `hilbertResidueMulChar ε hn hn1 H hA a`: for \(a\in F^\times\), the multiplicative character of
  \(\mathbb F_q\) induced (`residueMulChar` of `KPWhittakerSimpleShellValues`) by the character
  \(u\mapsto\varepsilon(H(a,u))\) of \(F^\times\), which is trivial on the principal units by the
  previous item. `hilbertResidueMulChar_apply` gives its value
  \(\varepsilon(H(a,\tilde b))\) at \(b\in\mathbb F_q^\times\). When \(H\) is the tame
  Hilbert symbol of order \(n\), this is the residue-field character of
  \(u\mapsto\varepsilon((a,u)_n)\). It is not the classical tame symbol itself: in the
  arithmetic convention of `Langlands.KTheory.HilbertNormResidueTameStatement`, the order-\(n\)
  symbol is obtained by applying the residue power homomorphism to the inverse of the tame
  symbol. This file does not use that formula.

## The unit law at a torus evaluation

`KPPrincipalSeriesCharacter.torusEvaluation_mul_left`: a vector of the induced torus
representation satisfies \(v(hm)=\omega(h)\,v(m)\) for \(h\in\Omega\); this is the defining property
of the induced space.

`KPPrincipalSeriesCharacter.torusEvaluation_mul_kpSimpleGaussTorus_mul_left`: let
\(x\in\tilde T\) have coordinate \(u\) at position \(i\) and \(1\) elsewhere, and suppose that \(x\)
and \(x'=g^{-1}xg\) (`torusPermutationConj σ hg x`, with coordinate \(u\) at position \(i+1\)) both
lie in \(\Omega\) with \(\omega(x')=\omega(x)\). Let \(\gamma_t\) = `kpSimpleGaussTorus hn i hg t`.
Then, for every \(b\in\tilde T\), \(t\in F^\times\) and every vector \(v\),
\[
v(b\,\gamma_{ut})=\varepsilon\bigl(H(b_i\,b_{i+1}^{-1}\,t^{-1},\,u)\bigr)\,v(b\,\gamma_t).
\]
Proof: `kpSimpleGaussTorus_mul_left` gives \(\gamma_{ut}=x'\gamma_t x^{-1}\), and the group identity
above writes \(b\gamma_{ut}\) as \([b,x']\,[b\gamma_t,x^{-1}]\,(x'x^{-1})\,(b\gamma_t)\); the
commutator \([b\gamma_t,x^{-1}]\) is central. By `commutatorElement_leviPreimage` and
`torusCommutatorPairing_mulSingle`, \([b,x']=\iota(H(X,u))\) and
\([b\gamma_t,x^{-1}]=\iota(H(Y,u^{-1}))\), with
\(X=\det(b)^{2c+1}/b_{i+1}\) and \(Y=\det(b\gamma_t)^{2c+1}/(b\gamma_t)_i\). Since
\(\det\gamma_t=-1\) and \((\gamma_t)_i=-t^{-1}\) (`diagonalDeterminant_torusUnits_kpSimpleGaussTorus`,
`torusUnits_kpSimpleGaussTorus`), \(Y=\det(b)^{2c+1}\,t/b_i\), so
\(X/Y=b_i b_{i+1}^{-1}t^{-1}\). The element \([b,x'][b\gamma_t,x^{-1}](x'x^{-1})\) lies in \(\Omega\)
(the coefficients lie in \(\Omega\) because \(\Omega\) is maximal abelian and contains the center),
and \(\omega\) takes on it the value
\(\varepsilon(H(X,u))\,\varepsilon(H(Y,u^{-1}))\,\omega(x')\,\omega(x)^{-1}
=\varepsilon(H(X/Y,u))\), using the coefficient law `P.coefficient`.

## The unit law of the shell function

Write \(b'=g^{-1}bg\) (`torusPermutationConj σ hg b`).

- `residueAbsoluteNNReal_of_ord_eq_zero`: \(|u|=1\) when \(\operatorname{ord}u=0\).
- `kpSimpleShellUnits_mul_of_mem_subgroup` and `kpSimpleShellFunction_mul_of_mem_subgroup`:
  under the hypotheses on \(x\) above,
  \[
  \Phi(tu)=|u|^{-1}\,\varepsilon\bigl(H(b'_i\,b'^{-1}_{i+1}\,t^{-1},\,u)\bigr)\,\Phi(t)
  \qquad(t\in F^\times).
  \]
  This follows from `kpSimpleShellUnits_eq` (\(\Phi(t)=|t|^{-1}\,v(b'\gamma_t)\)) and the previous
  section applied at \(b'\). Unlike `kpSimpleShellFunction_mul_of_eigen`, it holds for every
  vector \(v\).

## Residual characters of the shells

- `kpSimpleResidueCharacter ε hn i hg hn1 H hA b t` is the character
  `hilbertResidueMulChar` at \(a=b'_i\,b'^{-1}_{i+1}\,t^{-1}\), that is,
  \(\chi_t(\bar u)=\varepsilon(H(b'_i b'^{-1}_{i+1}t^{-1},\tilde u))\).
- `KPSimpleUnitsCompatible P i hg` is the hypothesis that for every \(u\) with
  \(\operatorname{ord}u=0\) there is \(x\in\tilde T\) with coordinate \(u\) at position \(i\) and
  \(1\) elsewhere such that \(x\in\Omega\), \(g^{-1}xg\in\Omega\) and
  \(\omega(g^{-1}xg)=\omega(x)\). It concerns inducing subgroups that contain lifts of the
  diagonal units at positions \(i\) and \(i+1\); this file does not verify it for any particular
  inducing subgroup.
- `kpSimpleShellFunction_mul_residueLift`: under `KPSimpleUnitsCompatible`,
  \(\Phi(t\tilde a)=\chi_t(a)\,\Phi(t)\) for \(a\in\mathbb F_q^\times\). Since \(|u|=1\) for
  \(\operatorname{ord}u=0\), the unit law reads \(\Phi(tu)=\varepsilon(H(a,u))\Phi(t)\), and
  `apply_mul_residueLift_eq_residueMulChar` turns it into the residual form.

## Shell values

Under `KPSimpleUnitsCompatible`, with a Haar measure \(\mu_F\), \(\psi\) trivial on the valuation
ring (`hψ0`), and the remaining hypotheses of `KPWhittakerSimpleShellValues`
(`hn1`: \(|n|=1\); `hχ1`: the root power character is trivial on units):

- `kpSimpleShellIntegral_one_eq_gaussSum_of_unitsCompatible`:
  \(S_1=\mu_F(\mathfrak p^2)\,g(\chi_\varpi^{-1},\psi_{\mathbb F_q})\,\Phi(\varpi)\), with
  \(\chi_\varpi\) the residual character at \(t=\varpi\) and \(\psi_{\mathbb F_q}\) =
  `residueAddChar ψ.complex hψ0` (Mathlib's `gaussSum`).
- `kpSimpleShellIntegral_of_nonpos_of_unitsCompatible`: for \(k\le 0\),
  \(S_k=\mu_F(\mathfrak p^{k+1})\,\bigl(\sum_{a\in\mathbb F_q}\chi_{\varpi^k}(a)\bigr)\,
  \Phi(\varpi^k)\).
- `kpSimpleShellIntegral_of_nonpos_eq_zero_of_unitsCompatible`: \(S_k=0\) for \(k\le 0\) when
  \(\chi_{\varpi^k}\) is nontrivial.

Here \(\mu_F(\mathfrak p^m)\) is `μF.real (FML.lattice F m)`. These are
`kpSimpleShellIntegral_one_eq_gaussSum`, `kpSimpleShellIntegral_of_nonpos` and
`kpSimpleShellIntegral_of_nonpos_eq_zero` with the hypothesis on \(\Phi\) supplied by
`kpSimpleShellFunction_mul_residueLift`.

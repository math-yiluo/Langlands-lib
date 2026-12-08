# Simple intertwiners on tame, unit-symmetric principal series

Let \(I\) be the convergent simple intertwiner from a principal series character \(P\) of the
\(n\)-fold Kazhdan–Patterson cover of \(\mathrm{GL}_{r+1}\) to its Weyl twist by a lift \(g\) of the
simple transposition \(s_i\), and let \(I^\sharp\) be its transpose on torus functionals
(`kpWhittakerTranspose`). The module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleHilbertShell` writes
\(I^\sharp(\mathrm{ev}_b)\), for the torus evaluation \(\mathrm{ev}_b\) at \(b\) in the covered
torus \(\tilde T\), as a Gauss-sum term plus one nonpositive-shell term. This file specializes
that formula to an **exceptional** central character:

- if \(s_i\) fixes the class of \(b\) (\(n\mid e-1\), where \(e\) is the order of the simple-root
  ratio of \(g^{-1}bg\)), then \(I^\sharp(\mathrm{ev}_b)=0\);
- otherwise, for an explicit partner \(b_2\) of \(b\), \(I^\sharp(\mathrm{ev}_{b_2})\) is the
  multiple of \(I^\sharp(\mathrm{ev}_b)\) by an explicit scalar, which is nonzero. So the span of
  the two images has dimension at most one. This file does not prove that
  \(I^\sharp(\mathrm{ev}_b)\) itself is nonzero.

It also gives a condition on the inducing datum, `IsTameUnitSymmetric`, under which the unit
hypothesis `KPSimpleUnitsCompatible` of the shell computation holds for every simple reflection
and is preserved by Weyl twists.

These are the rank-one facts of Kazhdan and Patterson, *Metaplectic forms*, Section I.3: the
matrix coefficients of Lemma I.3.3 (stated on printed pp. 77–78, proved on pp. 80–85), and their
use for an exceptional character in Corollary I.3.4 and in the proof of Theorem I.3.5
(pp. 78–80). Kazhdan and Patterson express these relations through the coefficients
\(T(s,\omega',\eta,\eta')\) acting on functions on \(\tilde T\). This file proves the
corresponding facts for the convergent simple intertwiner on torus functionals.

Notation: \(\varpi\) is `LocalField.uniformizer F`, \(\varpi_0\) is \(\varpi\) as a unit,
\(q\) is `LocalField.residueCardinality F`, \(\mathbb F_q\) is `𝓀[F]`, \(\gamma_t\) is
`kpSimpleGaussTorus hn i hg t`, \(y=g^{-1}bg\) is `torusPermutationConj σ hg b`, \(\Phi\) is the
shell function `kpSimpleShellFunction hn P i hg b v`, \(\iota\) is the inclusion of the coefficients
\(\mu_n\) into \(\tilde T\), and \(v(m)\) is the torus evaluation `P.torusEvaluation m v`. The cocycle
hypotheses are those of `Langlands.Covering.KazhdanPatterson.KPWhittakerShellFunction`: `hσ` says
that the cocycle on the diagonal torus is `torusPairing H c`.

## Conjugating integral diagonal lifts

`torusPermutationConj_torusSection hD₀ hg ht`: suppose \(\sigma\) has some splitting \(D_0\) with
`IsKPNormalizedIntegralSplitData σ D₀ hn`. Let \(g\) be any lift of the permutation matrix of
\(w\), and let \(t\) have integral unit entries. Then \(g^{-1}\,s(\mathrm{diag}(t))\,g =
s(\mathrm{diag}(t\circ w))\) for the distinguished lift \(s\) = `torusSection σ`, with no
coefficient. Two lifts of the same permutation differ by a central element, so one may take
\(g=s(w)\). By the normalized splitting, \(s(w)\) and \(s(\mathrm{diag}(t))\) are values of the
homomorphism `D₀.lift`, and so is their conjugate, which is the distinguished lift of the
conjugated diagonal matrix (`permutation_inv_mul_diagonalUnits_mul`). The splitting \(D_0\) only
enters through this algebraic consequence; it need not be the splitting of the inducing datum.

## Tame, unit-symmetric inducing data

`KPPrincipalSeriesCharacter.IsTameUnitSymmetric P c`: the inducing subgroup of \(P\) is the tame
subgroup `kpTameInducingSubgroup σ c` of Kazhdan–Patterson §I.1. Moreover, for some character
\(\eta\) of \(F^\times\), the character of \(P\) at \(s(\mathrm{diag}(t))\) is
\(\eta(t_1\cdots t_{r+1})\) whenever \(t\) has integral unit entries. In the setup of
Lemma I.3.3 (printed p. 77), Kazhdan and Patterson choose an extension \(\omega'\) that is trivial
on the canonical lift of \(\mathrm{diag}(1,\dots,u,u^{-1},\dots,1)\) for the chosen simple root and
every unit \(u\) of the valuation ring. Each such matrix has determinant \(1\), so the
determinant condition of `IsTameUnitSymmetric` implies this unit-coroot condition for every
simple root at once, while still allowing characters of the determinant on the integral diagonal
lifts. It is a derived sufficient condition for the comparison of unit lifts used in the shell
computation (`KPSimpleUnitsCompatible`).

- `IsTameUnitSymmetric.torusSection_mem`: such lifts lie in the inducing subgroup
  (`torusSection_mem_kpTameInducingSubgroup`).
- `IsTameUnitSymmetric.weylTwist hD₀ hP hg`: the Weyl twist `P.weylTwist hg` is again tame and
  unit-symmetric, with the same \(\eta\). The tame subgroup is stable under the twist
  (`kpTameInducingSubgroup_comap_torusPermutationConj`); by the previous section, the twisted
  character at \(s(\mathrm{diag}(t))\) is the character of \(P\) at \(s(\mathrm{diag}(t\circ w))\),
  and the determinant does not change.
- `IsTameUnitSymmetric.kpSimpleUnitsCompatible hD₀ hP i hg`: `KPSimpleUnitsCompatible P i hg`
  holds. For a unit \(u\) of the valuation ring take \(x=s(\mathrm{diag}(u e_i))\). Its conjugate is
  \(s(\mathrm{diag}(u e_{i+1}))\), and both character values are \(\eta(u)\).

## Volumes of lattices

For an additive Haar measure \(\mu_F\) and \(\mathfrak p^k\) = `FML.lattice F k`:

- `lattice_subset_lattice`: \(\mathfrak p^k\subseteq\mathfrak p^j\) for \(j\le k\).
- `measureReal_lattice_eq_mul_succ`: \(\mu_F(\mathfrak p^k)=q\,\mu_F(\mathfrak p^{k+1})\). The
  shell of order \(k\) is \(\mathfrak p^k\setminus\mathfrak p^{k+1}\) (`ordShell_eq_diff`), and
  its volume is \((q-1)\mu_F(\mathfrak p^{k+1})\). This is `setIntegral_ordShell_eq_finsum` for
  the constant function \(1\), together with Mathlib's `Fintype.card_units`.
- `measureReal_lattice_eq_pow_mul`: \(\mu_F(\mathfrak p^k)=q^m\mu_F(\mathfrak p^{k+m})\) for
  \(m\ge 0\), by induction.

## Arithmetic of the Hilbert symbol

- `zpow_eq_zpow_of_pow_eq_one_of_sq_eq_one`: in a group, if \(s^n=1\) and \(s^2=1\), then
  \(s^a=s^b\) whenever \(a-b=nk+2l\).
- `kpSurvivingShellIndex_add_add_two`: let \(j_0\) = `kpSurvivingShellIndex n e` and let \(j_1\) =
  `kpSurvivingShellIndex n (e + 2(j₀+1))`. If \(n\nmid e-1\), then \(j_0+j_1+2=n\). Indeed
  \(n\mid j_0+j_1+2\) and \(2\le j_0+j_1+2\le 2n\); the value \(2n\) forces \(j_0=n-1\), hence
  \(n\mid e-1\).
- `hilbertResidueMulChar_mul`: the residual characters `hilbertResidueMulChar` of
  \(u\mapsto\varepsilon(H(a,u))\) are multiplicative in \(a\).
- `hilbertResidueMulChar_neg_one`: the value of this character at \(-1\in\mathbb F_q\) is
  \(\varepsilon(H(a,-1))\). The chosen lift of \(-1\) differs from \(-1\) by a principal unit, on
  which \(H(a,\cdot)\) is trivial (`eq_one_of_le_ord_sub_one`).
- `hilbert_neg_self`: \(H(a,-a)=1\) for \(H\) the Hilbert symbol of order \(n\) or its inverse
  (`SteinbergSymbol.neg_self` for `hilbertNormResidueSteinbergSymbol`).
- `hilbert_sign_identity`: in the tame case, let \(\operatorname{ord}a=e\), and let
  \(j_0,j_1\) be integers with \(n\mid e+j_0\) and \(j_0+j_1+2=n\). Then
  \[
  H(a\varpi^{-1},-1)\,H(\varpi,\varpi^{-(j_0+1)})=H(\varpi^{-j_1},\varpi^{-(j_0+1)}).
  \]
  All three symbols are powers of \(s=H(\varpi,-1)\), and \(s^2=1\). The unit part of \(a\) pairs
  trivially with \(-1\) (`hilbert_forall_unitGroup_eq_one_iff`), and \(H(\varpi,\varpi)=s\) by
  `hilbert_neg_self`. With \(e+j_0=nm\), the two exponents differ by
  \(n(m-j_0-1)+j_0(j_0+1)\), and \(j_0(j_0+1)\) is even.

## Torus evaluations at powers of the uniformizer

- `kpSimpleShellFunction_uniformizer_zpow`: \(\Phi(\varpi^k)=q^k\,v(y\gamma_{\varpi_0^k})\), from
  `kpSimpleShellUnits_eq` and \(|\varpi^k|=q^{-k}\).
- `torusEvaluation_kpSimpleGaussTorus_pow_mul`: for every \(m\in\tilde T\),
  \(v(m\gamma_{y^n t})=\chi(y)\,v(m\gamma_t)\), with \(\chi\) the root power character at
  \((i+1,i)\) (`KPPrincipalSeriesCharacter.representation_kpSimpleGaussTorus_pow_mul`).
- `kpRootPowerCharacter_succ_castSucc_apply_of_exceptional`: for an exceptional central
  character, \(\chi(y)=|y|^{-1}\) (`kpRootPowerCharacter_succ_castSucc_of_exceptional`).

## The row of a torus evaluation

`kpWhittakerTranspose_simple_torusEvaluation_of_exceptional`: assume the hypotheses of
`kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert`, with the exceptional condition
`IsKPExceptionalCharacter` in place of the conditions on \(\chi\) and \(\pi\) there. Let
\(e=\operatorname{ord}(y_iy_{i+1}^{-1})\) and \(j_0\) = `kpSurvivingShellIndex n e`. Then
\[
I^\sharp(\mathrm{ev}_b)(v)=\mu_F(\mathcal O)\Bigl(q^{-1}g(\chi_\varpi^{-1},\psi_{\mathbb F_q})\,
v(y\gamma_{\varpi_0})+v(y\gamma_{\varpi_0^{-j_0}})\Bigr),
\]
where \(\chi_\varpi\) = `kpSimpleResidueCharacter ε hn i hg hn1 H hA b ϖ₀` and
\(\psi_{\mathbb F_q}\) = `residueAddChar ψ.complex hψ0`. The proof substitutes
\(\chi(\pi^{-1})=q^{-1}\), the two values of \(\Phi\) above and the lattice volumes
\(\mu_F(\mathfrak p^2)=q^{-2}\mu_F(\mathcal O)\),
\(\mu_F(\mathfrak p^{1-j_0})=q^{j_0-1}\mu_F(\mathcal O)\) into the formula of
`KPWhittakerSimpleHilbertShell`. The coefficient \((1-q^{-1})^{-1}(q-1)\) becomes \(q\).

## Fixed classes

`kpWhittakerTranspose_simple_torusEvaluation_eq_zero_of_dvd`: under the same hypotheses, if
\(n\mid e-1\), then \(I^\sharp(\mathrm{ev}_b)=0\). The residual character \(\chi_\varpi\) is trivial
(`kpSimpleResidueCharacter_zpow_eq_one_iff`), so the Gauss sum is \(-1\) (Mathlib's
`gaussSum_one_left`). Moreover \(j_0=n-1\), and the power law with
\(\varpi_0=\varpi_0^n\varpi_0^{1-n}\) gives \(v(y\gamma_{\varpi_0})=q\,v(y\gamma_{\varpi_0^{1-n}})\).
The two terms cancel. In terms of the dot action of the symmetric group, this is the case where
\(s_i\) fixes the class of \(b\).

## Free pairs

- `mul_inv_mul_eq_commutator_mul`: in a group, \(x'x^{-1}\gamma=[x^{-1},\gamma]\,(x'\gamma x^{-1})\)
  when \([x^{-1},\gamma]\) commutes with \(x'\).
- `mul_inv_mul_kpSimpleGaussTorus`: let \(x\) have coordinate \(u\) at position \(i\) and \(1\)
  elsewhere, and let \(x'=g^{-1}xg\). Then \(x'x^{-1}\gamma_t=\iota(H(t,u))\,\gamma_{ut}\). It uses
  \(\gamma_{ut}=x'\gamma_tx^{-1}\) (`kpSimpleGaussTorus_mul_left`) and the commutator formula
  `commutatorElement_kpSimpleGaussTorus`, where
  \(\det(\gamma_t)^{2c+1}(\gamma_t)_i^{-1}=(-1)/(-t^{-1})=t\).
- `torusEvaluation_mul_inv_mul_kpSimpleGaussTorus`: consequently
  \(v(m\,x'x^{-1}\gamma_t)=\varepsilon(H(t,u))\,v(m\gamma_{ut})\) for every \(m\in\tilde T\).
- `kpSimplePartnerShift σ i j` is \(x=s(\mathrm{diag}(u e_i))\) with \(u=\varpi_0^{-(j+1)}\).
  `kpSimplePartner σ i hg j b` is the element \(b_2\) with \(g^{-1}b_2g=y\,x'x^{-1}\)
  (`torusPermutationConj_kpSimplePartner`). By `kpSimplePartner_ratio`, its simple-root ratio is
  \(y_iy_{i+1}^{-1}\varpi_0^{2(j+1)}\), so its order is \(e+2(j+1)\).

`kpWhittakerTranspose_simple_torusEvaluation_kpSimplePartner`: under the hypotheses of the row
formula, if \(n\nmid e-1\), then for \(b_2\) = `kpSimplePartner σ i hg j₀ b`,
\[
I^\sharp(\mathrm{ev}_{b_2})=q^{-1}\,g(\chi_\varpi,\psi_{\mathbb F_q})\,
\varepsilon\bigl(H(\varpi_0,\varpi_0^{-(j_0+1)})\bigr)\;I^\sharp(\mathrm{ev}_b).
\]
In the row formula for \(b_2\), let \(j_1\) be the index for \(e+2(j_0+1)\). The proof uses five
facts:

- by `torusEvaluation_mul_inv_mul_kpSimpleGaussTorus`, the two evaluations are
  \(\varepsilon(H(\varpi_0,u))\,v(y\gamma_{\varpi_0^{-j_0}})\) and
  \(\varepsilon(H(\varpi_0^{-j_1},u))\,v(y\gamma_{\varpi_0^{1-n}})\), with
  \(j_0+j_1+2=n\) (`kpSurvivingShellIndex_add_add_two`);
- \(v(y\gamma_{\varpi_0})=q\,v(y\gamma_{\varpi_0^{1-n}})\) by the power law;
- the residual character of \(b_2\) is \(\chi_\varpi^{-1}\), since the product of the two has a
  parameter of order \(2(e+j_0)\), divisible by \(n\) (`hilbertResidueMulChar_eq_one_iff`);
- \(g(\chi^{-1})g(\chi)=\chi(-1)\,q\) for \(\chi=\chi_\varpi\ne 1\) (Mathlib's
  `gaussSum_mul_gaussSum_eq_card` and `mul_gaussSum_inv_eq_gaussSum`; \(\psi_{\mathbb F_q}\) is
  primitive because it is nontrivial);
- \(\chi(-1)\,\varepsilon(H(\varpi_0,u))=\varepsilon(H(\varpi_0^{-j_1},u))\) by
  `hilbertResidueMulChar_neg_one` and `hilbert_sign_identity`.

So the coefficient matrix of the pair is singular; this corresponds to the relation between the
two values of \(c\) in Corollary I.3.4. The theorem does not state that the constant is nonzero;
this follows from `gaussSum_residueAddChar_ne_zero`, since the other two factors are \(q^{-1}\)
and a value of the unit-valued character \(\varepsilon\). The span of the two images therefore
has dimension at most one; that it equals one would need \(I^\sharp(\mathrm{ev}_b)\ne0\), which
this file does not prove.

# The nonpositive shells of a simple intertwiner for the Hilbert symbol

Let \(I\) be a convergent simple intertwiner from a principal series character \(P\) of the
cover of \(\mathrm{GL}_{r+1}(F)\) to its twist by the simple transposition \(s_i\). The module
`Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTranspose` writes the transpose
\(I^\sharp\) on the evaluation \(\mathrm{ev}_b\) at a torus coordinate \(b\) as
\[
I^\sharp(\mathrm{ev}_b)(v)=S_1+\bigl(1-\chi(\pi^{-1})\bigr)^{-1}\sum_{j=0}^{n-1}S_{-j},
\]
where \(S_k\) is the shell integral `kpSimpleShellIntegral` of order \(k\) and \(\chi\) is the root
power character. The module `Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameShell`
evaluates each \(S_k\) through a residual character \(\chi_t\) of the residue field
\(\mathbb F_q\), the residual character of \(u\mapsto\varepsilon(H(a\,t^{-1},u))\) with
\(a=b'_i\,b'^{-1}_{i+1}\), \(b'=g^{-1}bg\). This file takes for \(H\) the Hilbert symbol of order
\(n\) or its inverse, in the tame case \(|n|=1\). Then \(\chi_t\) is trivial exactly when \(n\)
divides \(\operatorname{ord}(a\,t^{-1})\). So among the shells of orders \(0,-1,\dots,-(n-1)\)
there is exactly one index \(j_0\) whose residual character is trivial; every other shell integral
in this finite sum vanishes under the shell hypotheses, the integral at \(j_0\) has the explicit
value below (which may still be zero, for instance at \(v=0\)), and \(I^\sharp(\mathrm{ev}_b)\)
is a sum of two explicit terms.

This is the computation of the rank-one integral in Kazhdan and Patterson's proof of
Lemma I.3.3 of *Metaplectic forms* (Section I.3; the lemma is stated on printed pp. 77–78 and
proved on pp. 80–85). The shell evaluation is on pp. 83–85: p. 83 performs the cutoff and splits
the integral by the absolute value of the variable; p. 84 gives the Gauss sum on the shell
\(|z|=q\) and, by averaging over the units, the congruence that selects the terms with
\(|z|\le 1\); p. 85 gives the resulting coefficient.

Notation: \(\varpi\) is `LocalField.uniformizer F`, \(\mathbb F_q\) is `𝓀[F]`, \(\tilde c\) is the
chosen lift `residueLift c` of a residue \(c\), and \(H\) satisfies
`hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹`,
as in the statement `KPExceptionalWhittakerDimensionStatement`.

## Units of the valuation ring

- `unitGroup_eq_ker_orderHom_of_localField`: the integral units `FML.unitGroup F` are the kernel
  of the normalized order `LocalTorusCover.orderHom F`.
- `natCast_residue_ne_zero_of_abs_eq_one`: if \(|n|=1\), then \(n\neq 0\) in \(\mathbb F_q\). The
  element \(n\) is an integral unit, so its residue is a unit.
- `residueLiftUnit_mem_unitGroup`: the lift \(\tilde c\) of \(c\in\mathbb F_q^\times\) is an
  integral unit.
- `exists_le_ord_mul_residueLiftUnit_inv_sub_one`: every \(u\) with \(\operatorname{ord}u=0\) is
  \(\tilde c\) times a principal unit, for \(c\) the residue of \(u\):
  \(\operatorname{ord}(u\tilde c^{-1}-1)\ge 1\).

## The Hilbert symbol on units

- `hilbert_swap`: \(H(b,a)=H(a,b)^{-1}\), from the skew-symmetry of the Hilbert symbol
  (`KTheory.hilbertNormResidue_mul_swap`).
- `hilbert_forall_unitGroup_eq_one_iff`: for \(n\) prime to the residue characteristic and
  \(\operatorname{ord}a=e\), one has \(H(a,u)=1\) for every integral unit \(u\) exactly when
  \(n\mid e\). For the forward direction, suppose \(H(a,u)=1\) for every integral unit \(u\).
  By `LocalTorusCover.hilbertPairing_unit_iff`, the normalized order homomorphism sends \(a\) to a
  multiple \(nk\). With \(\beta\) the \(k\)-th power of the uniformizer `localUniformizer F`,
  the quotient \(w=a\beta^{-n}\) is then an integral unit, so
  \(\operatorname{ord}a=n\operatorname{ord}\beta\) and \(n\mid e\). Conversely, if \(e=nm\),
  write \(a=w\beta^n\) with \(\operatorname{ord}\beta=m\) and \(w\) an integral unit. Then
  \(H(a,u)=H(w,u)\,H(\beta,u)^n\): the first factor is \(1\) by `hilbertPairing_unit_iff` for the
  order-zero element \(w\), and the second because \(H\) takes values in \(\mu_n\).
- `hilbertResidueMulChar_eq_one_iff`: for \(\operatorname{ord}a=e\), the residual character
  `hilbertResidueMulChar ε hn hn1 H hA a`, \(\bar u\mapsto\varepsilon(H(a,\tilde u))\), is trivial
  exactly when \(n\mid e\). If the character is trivial, then \(H(a,\tilde c)=1\) for all
  \(c\in\mathbb F_q^\times\), since \(\varepsilon\) is faithful. \(H(a,\cdot)\) is trivial on the
  principal units (`eq_one_of_le_ord_sub_one`), and every integral unit is a lift times a
  principal unit, so \(H(a,u)=1\) for every integral unit \(u\). The previous item then gives
  \(n\mid e\). The converse follows from the same item.

## The shell with trivial residual character

- `kpSurvivingShellIndex n e`: the residue \(j_0\in\{0,\dots,n-1\}\) of \(-e\) modulo \(n\), as
  an element of `Fin n`.
- `dvd_add_iff_eq_kpSurvivingShellIndex`: for \(j\in\{0,\dots,n-1\}\), \(n\mid e+j\) exactly when
  \(j=j_0\).
- `kpSimpleResidueCharacter_zpow_eq_one_iff`: with \(e=\operatorname{ord}(b'_i\,b'^{-1}_{i+1})\),
  the residual character of the shell function at \(\varpi^k\) (`kpSimpleResidueCharacter` at
  \(t=\varpi^k\)) is trivial exactly when \(n\mid e-k\), since
  \(\operatorname{ord}(b'_i b'^{-1}_{i+1}\varpi^{-k})=e-k\).
- `sum_kpSimpleShellIntegral_eq_of_hilbert`: under `KPSimpleUnitsCompatible` and the hypotheses
  of the shell values in `KPWhittakerSimpleTameShell`,
  \[
  \sum_{j=0}^{n-1}S_{-j}=\mu_F(\mathfrak p^{1-j_0})\,(q-1)\,\Phi(\varpi^{-j_0}),
  \]
  with \(q\) = `Fintype.card 𝓀[F]` and \(\mu_F(\mathfrak p^m)\) = `μF.real (FML.lattice F m)`. The
  shells with \(j\ne j_0\) vanish by
  `kpSimpleShellIntegral_of_nonpos_eq_zero_of_unitsCompatible`. For \(j=j_0\) the character is
  trivial, and its sum over \(\mathbb F_q\) is the number \(q-1\) of units (Mathlib's
  `MulChar.sum_one_eq_card_units`).

## The transpose on a torus evaluation

`kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert`: under the hypotheses of
`kpWhittakerTranspose_simple_torusEvaluation_eq_shellSum`, together with `hH`,
`KPSimpleUnitsCompatible P i hg` and \(e=\operatorname{ord}(b'_i\,b'^{-1}_{i+1})\), for every
Haar measure \(\mu\) on the Whittaker subgroup and every vector \(v\),
\[
I^\sharp(\mathrm{ev}_b)(v)=\mu_F(\mathfrak p^2)\,g(\chi_\varpi^{-1},\psi_{\mathbb F_q})\,
\Phi(\varpi)+\bigl(1-\chi(\pi^{-1})\bigr)^{-1}\mu_F(\mathfrak p^{1-j_0})\,(q-1)\,
\Phi(\varpi^{-j_0}),
\]
where \(\chi_\varpi\) is the residual character at \(t=\varpi\), \(\psi_{\mathbb F_q}\) =
`residueAddChar ψ.complex hψ0`, \(g\) is Mathlib's `gaussSum`, and \(\Phi\) is the shell function
`kpSimpleShellFunction hn P i hg b v`. The proof substitutes
`kpSimpleShellIntegral_one_eq_gaussSum_of_unitsCompatible` and
`sum_kpSimpleShellIntegral_eq_of_hilbert` into the shell sum. By `kpSimpleShellUnits_eq`,
\(\Phi(t)\) is \(|t|^{-1}\) times the value of \(v\) at \(b'\gamma_t\), with \(\gamma_t\) =
`kpSimpleGaussTorus hn i hg t`. So the two terms are multiples of the torus evaluations at
\(b'\gamma_\varpi\) and \(b'\gamma_{\varpi^{-j_0}}\).

# The diagonal compact Cartan subalgebra of \(U(n-1,1)\)

This module exhibits the diagonal compact Cartan subalgebra
\(\mathfrak t\) of the Lie algebra \(\mathfrak g=\mathfrak u(n-1,1)\) of
`clozelNoncompactZero n` and describes the real-linear forms on it.

## Entries of the Lie algebra

- `clozelNoncompactZero_coe_lie`: the bracket of \(\mathfrak g\) is the
  matrix commutator (definitional).
- `signatureMatrix_conj_apply`: \((JAJ)_{pq}=J_{pp}A_{pq}J_{qq}\) for the
  diagonal signature matrix \(J\).
- `re_apply_self_eq_zero`: the diagonal entries of \(X\in\mathfrak g\)
  are purely imaginary; the \((j,j)\) entry of \(X+JX^{*}J=0\) reads
  \(X_{jj}+\overline{X_{jj}}=0\).
- `IsDiag.commute'` and `diagonal_commutator_apply`: diagonal matrices
  commute, and \([\operatorname{diag}(d),Y]_{pq}=(d_p-d_q)Y_{pq}\).

## The Cartan subalgebra

- `clozelDiag t` is \(\operatorname{diag}(it_0,\dots,it_{n-1})\) for real
  \(t\); `clozelDiag_mem` shows it lies in \(\mathfrak g\).
- `clozelCartan n`: the Lie subalgebra \(\mathfrak t\) of the elements of
  \(\mathfrak g\) whose matrix is diagonal. `clozelCartanElem t` is
  \(\operatorname{diag}(it)\) as an element of \(\mathfrak t\), and
  `eq_clozelCartanElem` shows every element of \(\mathfrak t\) has this
  form with \(t_j=\operatorname{Im}X_{jj}\) (by `re_apply_self_eq_zero`).
- \(\mathfrak t\) is abelian (an `IsLieAbelian` instance).
- `clozelCartan_normalizer`: \(\mathfrak t\) is self-normalizing. If
  \(Y\) normalizes \(\mathfrak t\), then \([H,Y]\) is diagonal for the
  regular element \(H=\operatorname{diag}(i\cdot 0,i\cdot1,\dots,
  i(n-1))\); its \((p,q)\) entry is \(i(p-q)Y_{pq}\), so
  \(Y_{pq}=0\) for \(p\ne q\).
- `clozelCartan_le_realKAlgebra`: \(\mathfrak t\subseteq\mathfrak k\),
  since a diagonal matrix with imaginary entries is skew-Hermitian.
- `isCompactCartan_clozelCartan`: \(\mathfrak t\) is a compact Cartan
  subalgebra (`IsCompactCartan`): a nilpotent (abelian) self-normalizing
  subalgebra contained in \(\mathfrak k\).

## Forms on \(\mathfrak t\)

- `cartanForm ν` is the real-linear form
  \(X\mapsto\sum_j\nu_jX_{jj}\) on \(\mathfrak t\), for
  \(\nu\in\mathbb C^n\). In particular
  `cartanForm_clozelCartanElem`: \(\operatorname{diag}(it)\mapsto
  i\sum_j\nu_jt_j\), and `cartanForm_single`:
  \(\operatorname{diag}(ie_j)\mapsto i\nu_j\).
- `cartanForm_add`, `cartanForm_sub`, `cartanForm_smul`, `cartanForm_zero`:
  \(\nu\mapsto\) `cartanForm ν` is additive and complex-linear.
- `cartanForm_injective`: it is injective (evaluate at
  \(\operatorname{diag}(ie_j)\)).
- `clozelCartanElemLinear`: \(t\mapsto\operatorname{diag}(it)\) as a
  real-linear map \(\mathbb R^n\to\mathfrak t\); `form_clozelCartanElem`
  expands a form \(\lambda\) on \(\operatorname{diag}(it)\) as
  \(\sum_jt_j\lambda(\operatorname{diag}(ie_j))\).
- `eq_cartanForm`: every real-linear form \(\lambda:\mathfrak t\to\mathbb C\)
  equals `cartanForm ν` with
  \(\nu_j=-i\,\lambda(\operatorname{diag}(ie_j))\).

So the forms on \(\mathfrak t\) are identified with \(\mathbb C^n\), the
coordinates being taken against the basis \(\operatorname{diag}(ie_j)\).
This is the usual description of the diagonal compact Cartan subalgebra
of \(\mathfrak u(p,q)\) (Knapp, *Representation Theory of Semisimple
Groups*, 1986, Chapter IX and §XII.7).

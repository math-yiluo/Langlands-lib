# Vanishing of a normalized expansion on the open minimal chamber: proof

`chamberExpansionVanishing` proves `ChamberExpansionVanishingStatement`
(module `Langlands.Representation.RealReductive.ChamberExpansionVanishingStatement`) for all
universe levels.

Setting:

- \(P\) is a minimal parabolic pair of a real reductive group of inner type, with split part
  \(\mathfrak a\).
- \(E\) is a normalized coefficient expansion, and \(a\) is a fixed argument.
- \(S\) is a finite set. Every exponent \(\nu\) whose polynomial \(p_\nu=\) `E.polynomial ν a` is
  nonzero has the form \(\mu-\eta\) with \(\mu\in S\) and \(\eta\) in the additive monoid generated
  by the positive restricted roots.
- At every \(H\) in the open positive chamber, the terms
  \(p_\nu(H)e^{(\nu-\rho)(H)}\) are absolutely summable with sum zero.

The theorem concludes that every \(p_\nu\) is zero.

## Two auxiliary lemmas

- `finite_addSubmonoidClosure_apply_le`: take a finite set of real linear forms on a real vector
  space, all positive at a vector \(H_0\). Only finitely many elements \(\eta\) of the additive
  monoid they generate satisfy \(\eta(H_0)\le c\). Each such \(\eta\) is \(\sum_\alpha n_\alpha\alpha\)
  with \(n_\alpha\le\lfloor c/\alpha(H_0)\rfloor\).
- `exists_max_and_gap`: let a real function \(r\) on a nonempty set \(A\) have finite superlevel sets
  \(\{y\in A\mid c\le r(y)\}\). Then \(r\) attains a maximum \(M\) on \(A\), and some \(\delta>0\) has
  \(r(y)\le M-\delta\) whenever \(r(y)\neq M\).

## The proof

Suppose some \(p_{\nu_1}\neq0\). The proof proceeds in five steps.

1. **The top exponents.** Let \(H_0\) be `P.regularElement`. Every positive restricted root is
   positive at \(H_0\), by the definition of the positive roots of a parabolic pair. Put
   \(r(\nu)=\operatorname{Re}\nu(H_0)\) on the set \(A=\{\nu\mid p_\nu\neq0\}\). The superlevel set
   \(\{\nu\in A\mid c\le r(\nu)\}\) lies in the union over \(\mu\in S\) of
   \(\mu-\{\eta\mid\eta(H_0)\le\operatorname{Re}\mu(H_0)-c\}\). This union is finite by
   `finite_addSubmonoidClosure_apply_le` and `positiveRoots_finite`. By `exists_max_and_gap`
   there are:
   - a maximum \(M\) of \(r\), attained at some \(\nu_0\);
   - the finite set \(T_0=\{\nu\in A\mid r(\nu)=M\}\);
   - a gap \(\delta>0\) below \(M\).

   Put \(c(\nu)=\nu(H_0)-M\). Then \(c(\nu)\) is purely imaginary on \(T_0\), and
   \(\operatorname{Re}c(\nu)\le-\delta\) for the other \(\nu\in A\).

2. **Rays.** Fix \(H\in\mathfrak a\). Because there are only finitely many positive roots,
   \(H+tH_0\) lies in the open positive chamber for all \(t\ge T\). Multiply the vanishing series at
   \(H+tH_0\) by \(e^{\rho(H+tH_0)-tM}\). The \(\nu\)-th term becomes \(q_\nu(t)e^{c(\nu)t}\), where
   \(q_\nu=e^{\nu(H)}\cdot\)`affineLinePolynomial` \(p_\nu\) is the restriction of \(p_\nu\), in the
   coordinates of `Module.finBasis`, to the line through \(H\) in the direction \(H_0\). The degrees
   of the \(q_\nu\) are bounded by `E.degreeBound` (`natDegree_affineLinePolynomial_le` and
   `E.totalDegree_le`).

3. **Vanishing on each ray.** `sum_filter_eq_zero_of_hasSum_zero` (module
   `Langlands.Analysis.ImaginaryExponentialPolynomialVanishing`) applies with \(F=T_0\), and gives
   \(\sum_{\nu\in T_0,\ c(\nu)=w}q_\nu=0\) for every \(w\). Evaluation at \(t=0\) gives, for every
   \(H\in\mathfrak a\),
   \[
   \sum_{\nu\in F_0}p_\nu(H)\,e^{\nu(H)}=0,\qquad F_0=\{\nu\in T_0\mid c(\nu)=c(\nu_0)\}.
   \]

4. **Linear independence on \(\mathfrak a\).** Each \(H\mapsto p_\nu(H)\) is a polynomial function
   by `exists_mvPolynomial_eval_mem_polynomialFunctions`. The exponents in \(F_0\) are distinct
   real-linear maps \(\mathfrak a\to\mathbb C\). `PolyExpLimit.eq_zero_of_sum_eq_zero` (module
   `Langlands.Analysis.PolynomialExponentialUniqueness`) therefore shows that
   \(H\mapsto p_{\nu_0}(H)\) vanishes identically on \(\mathfrak a\).

5. **Contradiction.** The polynomial \(p_{\nu_0}\) vanishes at all real points. Each coordinate
   ranges over the infinite set \(\mathbb R\subset\mathbb C\), so `MvPolynomial.funext_set` gives
   \(p_{\nu_0}=0\). This contradicts \(\nu_0\in A\).

## Source

W. Casselman and D. Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Math. J. 49 (1982):

- Lemma 5.1, printed p. 888, and Theorem 5.6, printed p. 891: the expansion on the open chamber
  and its uniqueness.
- Lemma A.1.7, printed p. 924, proof printed pp. 925–927: uniqueness of exponential-polynomial
  expansions.

The Lean proof follows its own route, described above. It uses the regular element of the
parabolic pair as the direction of the rays, separates the top exponents by a gap, and then
applies the one-variable vanishing results.

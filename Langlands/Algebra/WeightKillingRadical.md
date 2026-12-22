# The Killing form of a Lie algebra with a weight decomposition

Let \(L\) be a finite-dimensional Lie algebra over a field \(K\) of arbitrary characteristic,
with Killing form \(\kappa(x,y)=\operatorname{tr}(\operatorname{ad}x\circ\operatorname{ad}y)\).
The first part of the module concerns an internal direct sum decomposition
\(L=\bigoplus_{a\in\Lambda}V_a\) indexed by an additive group \(\Lambda\) and compatible with
the bracket, \([V_a,V_b]\subseteq V_{a+b}\). This is the shape of the root space decomposition
of the Lie algebra of a split reductive group with respect to a split maximal torus, with
\(\Lambda\) the character lattice.

## Orthogonality and the value on a toral element

- `killingForm_eq_zero_of_add_ne_zero`: \(\kappa(V_a,V_b)=0\) unless \(a+b=0\). For
  \(x\in V_a\), \(y\in V_b\) the map \(\operatorname{ad}x\circ\operatorname{ad}y\) sends \(V_c\) into
  \(V_{a+b+c}\ne V_c\), so its trace vanishes (Mathlib's
  `LinearMap.trace_eq_zero_of_mapsTo_ne`).
- `killingForm_self_eq_sum`: if \(\operatorname{ad}h\) acts on each \(V_a\) by a scalar
  \(\varphi(a)\), then for any finite set \(s\) of indices containing every \(a\) with
  \(V_a\ne0\),
  \[
  \kappa(h,h)=\sum_{a\in s}\varphi(a)^2\dim V_a .
  \]
  The trace of \((\operatorname{ad}h)^2\) is computed piece by piece
  (`LinearMap.trace_eq_sum_trace_restrict'`).

## The radical of the Killing form is central

`mem_center_of_killingForm_eq_zero` assumes that the nonzero pieces are \(V_0\) and pieces
\(V_a\) with \(a\) in a set \(R\), that \(V_0\) is abelian, that \(\dim V_a=1\) for \(a\in R\),
and that for each \(a\in R\) some \(e\in V_a\), \(f\in V_{-a}\) have \(\kappa(e,f)\ne0\). It
proves that every \(x\) with \(\kappa(x,L)=0\) lies in the centre of \(L\).

Write \(x=\sum_a x_a\) with \(x_a\in V_a\). For \(a\in R\) and \(f\in V_{-a}\), orthogonality
gives \(\kappa(x_a,f)=\kappa(x,f)=0\); as \(V_a\) is a line spanned by a vector pairing
nontrivially with \(V_{-a}\), \(x_a=0\). So \(x\in V_0\). Then \(x\) commutes with \(V_0\), and
for \(z\in V_a\), \(a\in R\), the bracket \([x,z]\in V_a\) satisfies
\(\kappa([x,z],f)=\kappa(x,[z,f])=0\) for all \(f\in V_{-a}\) by invariance, hence
\([x,z]=0\). Thus \(x\) commutes with all of \(L\).

`isKilling_centerQuotient_of_killingForm` then shows that the quotient \(L/\mathfrak z(L)\) by
the centre has nondegenerate Killing form whenever the radical of \(\kappa\) is central. It
uses `killingForm_centerQuotient` from `Langlands.Algebra.KillingCenterQuotient`, which
identifies the Killing form of \(L/\mathfrak z(L)\) with that of \(L\) pulled back along the
projection.

## The square of a nilpotent adjoint map

`centerQuotientLieHom_ad_pow` records that powers of \(\operatorname{ad}e\) commute with the
projection \(L\to L/\mathfrak z(L)\).

`mem_range_ad_sq_of_mem_derived`: suppose \(L/\mathfrak z(L)\) has nondegenerate Killing
form, \(e\in[L,L]\), and \((\operatorname{ad}e)^n=0\) with \(n<\operatorname{char}K\) (for
characteristic \(0\), `ringChar K = 0` and the hypothesis cannot hold, so the statement is
about positive characteristic). Then \(e\in\operatorname{im}(\operatorname{ad}e)^2\). The
image \(\bar e\) of \(e\) satisfies \((\operatorname{ad}\bar e)^n=0\), so
`mem_range_ad_sq_of_pow_eq_zero` of `Langlands.Algebra.BoundedNilpotentTriple` gives
\(e-(\operatorname{ad}e)^2y\in\mathfrak z(L)\) for some \(y\). This element also lies in
\([L,L]\), and the centre meets the derived algebra trivially when \(L/\mathfrak z(L)\) has
nondegenerate Killing form (`isCompl_center_derived_of_isKilling_centerQuotient` of
`Langlands.Algebra.ReductiveCenterDerived`), so \(e=(\operatorname{ad}e)^2y\).

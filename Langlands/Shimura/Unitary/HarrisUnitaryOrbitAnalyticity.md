# Analyticity of matrix coefficients of Laplacian-finite vectors

The module `Langlands.Shimura.HarrisUnitaryOrbitAnalyticity` (file
`Langlands/Shimura/Unitary/HarrisUnitaryOrbitAnalyticity.lean`) concerns a representation
\(\pi\) of the Harris norm-one group \(G=\)`HarrisUnitaryGroup n I d` by bounded operators on a
complex normed space \(V\). Let \(W\) be a subspace of vectors whose orbit maps are
differentiable at the identity (`hdiff`) and that is stable under every orbit derivative
\(d\pi(Y)\) (`hmem`), as in `HarrisUnitaryCompactLaplacian`. The module proves that matrix
coefficients of vectors of \(W\) annihilated by a monic polynomial in the Laplacian
\(\Delta=\sum_kd\pi(X_k)^2\) are real analytic. The operator \(\Delta\) is a Laplacian of the
group: on matrix coefficients it acts as an elliptic operator with analytic coefficients, so the
statement is an instance of analytic elliptic regularity. The Lean proof makes this concrete in
the Cayley chart of `HarrisUnitaryCayleyChart` and applies the elliptic regularity theorem of
`VectorFieldWordAnalyticity`.

## Declarations

- `contDiffOn_harrisCayleyPoint_apply`: if \(Y\mapsto\pi(\exp Y)\pi(g)u\) is smooth at \(0\) for
  every \(g\), then for every continuous linear functional \(\lambda\) the coefficient
  \(x\mapsto\lambda(\pi(c(x))u)\) is smooth on the Cayley chart domain, where \(c=\)
  `harrisCayleyPoint n I d`.
- `fderiv_harrisCayleyPoint_apply_frame`: for such \(u\) with differentiable orbit map at \(0\),
  the derivative of this coefficient at \(x\) along the Cayley frame field of \(X\) is
  \(\lambda(\pi(c(x))\,d\pi(X)u)\). This is `fderiv_comp_harrisCayleyPoint_frame` with
  \(L=\lambda(\pi(c(x))\,d\pi(X)u)\), the derivative of \(t\mapsto\lambda(\pi(c(x)\exp(tX))u)\).
- `analyticOnNhd_harrisCayleyPoint_apply`: assume every \(u\in W\) has smooth translated orbit
  maps (`hsm`), and \(p(\Delta)w=0\) for a monic \(p\) and some \(w\in W\). Then
  \(x\mapsto\lambda(\pi(c(x))w)\) is real analytic on the Cayley domain.
- `analyticAt_harrisUnitaryExp_apply`: under the same hypotheses, \(t\mapsto\lambda(\pi(\exp(tY))w)\)
  is real analytic at \(0\) for every \(Y\) in the real Lie model.

## Proofs

For the analyticity on the Cayley domain, enumerate the frame \(X_a\) (`harrisLieFrame`) by
\(\mathrm{Fin}\,N\) and let \(B_a=d\pi(X_a)\) on \(W\), so that \(\Delta=\sum_aB_aB_a\). For a word
\(w'\) in the letters \(a\), let
\[
  G(w')(x)=\lambda\bigl(\pi(c(x))\,B_{w'}w\bigr),
\]
where \(B_{w'}\) is the product of the \(B_a\) along \(w'\). The frame fields are analytic and
span on the domain (`analyticOnNhd_harrisCayleyFrame`, `harrisCayleyFrame_span`).
`fderiv_harrisCayleyPoint_apply_frame` gives \(G(a::w')=\partial_{X_a}G(w')\), with
\(\partial_{X_a}\) the derivative along the Cayley frame field. \(G([])\) is smooth by
`contDiffOn_harrisCayleyPoint_apply`. Expanding
\(p(\Delta)=\sum_jp_j(\sum_aB_aB_a)^j\) with `sum_mul_self_pow_eq_sum_squareWord` and applying
the linear functional \(\lambda\circ\pi(c(x))\) turns \(p(\Delta)w=0\) into
\(\sum_jp_j\sum_iG(\mathrm{squareWord}\ i)(x)=0\), with top coefficient \(1\). The theorem
`analyticOnNhd_of_squareSum_polynomial` concludes.

For the one-parameter subgroup, `analyticAt_harrisCayleyCoord_exp` says that the Cayley
coordinates of \(\exp(tY)\) are analytic at \(t=0\) and start at \(0\), which lies in the domain.
Near \(0\) their Cayley points recover \(\exp(tY)\). Composing with the analytic coefficient on
the domain gives the claim.

# Spherical convolution on partial adelic traces

`Langlands.Stabilization.Global.heckeConvolution` proves
[`HeckeConvolutionStatement`](HeckeConvolution.md) by passing from the
character of one representation to the trace of a part of the spectrum.

Let $e$ preserve underlying functions. For a test $f$ at level $V$ and a
spherical test $h$ outside $V$, `HeckeConvolution.character` supplies a
test $g$ at the same level with underlying function $h*f$. This choice
precedes the choice of the infinitesimal character $\nu$, the outside
character $c$, and the Satake family $p$ realizing $c$.

Fix these labels and a realization. Write $a_i$ for `S.part d V ν c i`,
$\chi_i$ for the character of `S.rep i`, and $e(u)$ for the image of a
level test under `includeLevel` followed by $e$. By
[`HeckeBiInvariant.trace_part`](HeckeBiInvariant.md), the partial trace
at $u$ is $\sum'_i a_i\chi_i(e(u))$. For each $i$ we have
$$
  a_i\chi_i(e(g)) = \widehat h(p)\,\bigl(a_i\chi_i(e(f))\bigr).
$$
Indeed, if `S.rep i` has spherical label $c$, the character formula for
$g$ gives the equality after commuting $a_i$ past $\widehat h(p)$.
Otherwise the indicator in `AdelicSpectrum.part` makes $a_i$ zero.

The termwise identity gives equality of the sums by `tsum_congr`, and
`tsum_mul_left` factors out $\widehat h(p)$. This identity for complex
`tsum` holds without a summability hypothesis, so the argument applies
to arbitrary coefficients $d$ and makes no convergence claim.

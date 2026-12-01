# A pairing on degree-two function cochains of a product cover

Let \(X\) and \(Y\) be schemes over \(\operatorname{Spec}R\), and let
\(P\) be their fibre product, with projections \(p_1,p_2\). Let \(U\) and \(V\)
be affine covers of \(X\) and \(Y\), and let \(W\) be the product cover
(`productAffineCover`), with charts \(p_1^{-1}U_i\cap p_2^{-1}V_j\).

## Functions on products of affine opens

For affine opens \(U'\subseteq X\) and \(V'\subseteq Y\), the open
\(p_1^{-1}U'\cap p_2^{-1}V'\) (`prodOpen`) is affine, and its ring of functions is
the tensor product of the two rings over \(R\). This follows from
`isPushout_appLE`.

- `functionsProductEquiv`: the \(R\)-linear isomorphism
  \(\mathcal O(U')\otimes_R\mathcal O(V')\cong\mathcal O(p_1^{-1}U'\cap p_2^{-1}V')\).
  By `functionsProductEquiv_tmul`, it sends \(a\otimes b\) to
  \(p_1^*a\cdot p_2^*b\).
- `functionsProductEquiv_restrict_tmul`: restriction to smaller opens is
  restriction on both factors.
- `slantRight` and `slantLeft`: given a functional \(\psi\) on
  \(\mathcal O(V')\), contract the second factor and get a map to
  \(\mathcal O(U')\); given \(\varphi\) on \(\mathcal O(U')\), contract the
  first. They send \(p_1^*a\cdot p_2^*b\) to \(\psi(b)\,a\) and \(\varphi(a)\,b\)
  (`slantRight_tmul`, `slantLeft_tmul`). They satisfy
  \(\varphi\circ\mathrm{slantRight}_\psi=\psi\circ\mathrm{slantLeft}_\varphi\)
  (`dual_slantRight`). `slantRight` commutes with restriction in the first
  factor and `slantLeft` with restriction in the second
  (`slantRight_restrict`, `slantLeft_restrict`).

## Charts and shuffle paths

For tuples \(\sigma\) of indices of \(U\) and \(\tau\) of \(V\),
`productChart` is the product of their intersections. By
`productChart_le_inter`, it lies in the intersection of every tuple of product
charts whose coordinates come from \(\sigma\) and \(\tau\). `onChart` restricts
the value of a Čech cochain of \(W\) at a tuple to such a product chart, and is
zero when the inclusion fails. Restricting it further gives the value on the
smaller chart (`onChart_restrict`, `onChart_restrictCochain`).

For \(\sigma=(\sigma_0,\sigma_1)\) and \(\tau=(\tau_0,\tau_1)\), the two
shuffle paths are
\[
\mathrm{pathOne}=((\sigma_0,\tau_0),(\sigma_1,\tau_0),(\sigma_1,\tau_1)),\qquad
\mathrm{pathTwo}=((\sigma_0,\tau_0),(\sigma_0,\tau_1),(\sigma_1,\tau_1)).
\]
`pathDifference` sends a degree-two function cochain \(f\) of \(W\) to
\(f(\mathrm{pathOne})-f(\mathrm{pathTwo})\), restricted to the product of the
two edge intersections. This is the Eilenberg–Zilber shuffle map in bidegree
\((1,1)\).

`pathDifference_cechD`: for a degree-one cochain \(g\), the path difference of
\(\partial g\) is \((g_{v}(\sigma_1)-g_{v}(\sigma_0))-(g_{h}(\tau_1)-g_{h}(\tau_0))\).
Here \(g_v(i)\) is the value of \(g\) on the vertical edge
\(((i,\tau_0),(i,\tau_1))\) and \(g_h(j)\) its value on the horizontal edge
\(((\sigma_0,j),(\sigma_1,j))\). The proof expands both coboundaries by
`cechD_one_apply`; the two diagonal terms cancel.

## The pairing

Let \(\varphi\) and \(\psi\) be functionals on degree-one function cochains of
\(U\) and \(V\), and write \(\varphi_\sigma\), \(\psi_\tau\) for their
restrictions to the entries at \(\sigma\) and \(\tau\) (`tupleFunctional`).

- `crossPairing`: the functional
  \[
  f\longmapsto\sum_{\sigma,\tau}\varphi_\sigma\bigl(\mathrm{slantRight}_{\psi_\tau}
  (\mathrm{pathDifference}_{\sigma\tau}f)\bigr)
  \]
  on degree-two function cochains of \(W\), the sums running over pairs of
  indices of \(U\) and of \(V\).
- `crossPairing_cechD`: if \(\varphi\) and \(\psi\) vanish on Čech coboundaries,
  then the pairing vanishes on coboundaries.
- `crossCochain` and `crossPairing_crossCochain`: the front-back product of the
  pullbacks of degree-one cochains \(a\) and \(b\) along \(p_1\) and \(p_2\) has
  value \(p_1^*a(w_0,w_1)\cdot p_2^*b(w_1,w_2)\) at \((w_0,w_1,w_2)\). If \(a\)
  vanishes on constant tuples, its pairing is \(\varphi(a)\,\psi(b)\).

## Proofs

For `crossPairing_cechD`, the vertical edges give, for each \(\tau\), a
degree-zero cochain of \(U\): its value at \(i\) is \(\mathrm{slantRight}_{\psi_\tau}\)
of the vertical edge at \(i\) (`verticalSlant`). Since `slantRight` commutes
with restriction in the first factor, its Čech coboundary at \(\sigma\) is the
contracted vertical difference (`cechD_verticalSlant`). Summing over \(\sigma\)
gives \(\varphi\) of a coboundary, which is zero (`sum_tupleFunctional`). The
horizontal edges are treated the same way after `dual_slantRight`, using
`horizontalSlant` and \(\psi\).

For `crossPairing_crossCochain`, compute the restrictions of the pullbacks to
the product chart (`restrict_pullFunctions_fst`, `restrict_pullFunctions_snd`).
Along the first path the front edge has first coordinates \(\sigma\) and the
back edge has second coordinates \(\tau\). So the restricted value is
\(p_1^*a(\sigma)\cdot p_2^*b(\tau)\), the image of \(a(\sigma)\otimes b(\tau)\).
Along the second path the front edge has constant first coordinate
\(\sigma_0\), so its factor is zero. The contraction gives
\(\psi_\tau(b(\tau))\,\varphi_\sigma(a(\sigma))\), and summing gives
\(\varphi(a)\,\psi(b)\).

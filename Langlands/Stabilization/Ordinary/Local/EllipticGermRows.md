# Regrouping the centralizer terms in an individual germ

`EllipticGermRowsStatement` works at one input over a nonarchimedean
local field of characteristic zero, in the dual of the ambient invariant
test quotient. Let \(J\) index the upper terms \(r_j\) after transfer
and before weighting by \(i_j\). Suppose they vanish outside a subset
\(S\), intended to consist of the elliptic parameters with unchanged
split component on the primed centralizer. If \(S\) is empty, the
weighted sum vanishes.

For the other calculation `EllipticGermRows` uses the centre diagrams
and transfer factors of `GermLiftWeights` on \(S\to B\), with \(B\)
the barred elliptic parameters. Write \(v_s,\sigma_b\) for the unipotent
distributions on the primed and barred sides. Suppose the following
identities hold in fixed Haar coordinates.

* `Descent` expresses \(r_s\) as \(e_s d_s P_s^* v_s\), where \(P_s\)
  is `pull`, incorporating the maps of tests for cover, descent and
  transfer.
* `transfer` expands \(P_s^* v_s\) as the sum over representatives
  \(y\in Y\) of \(c[y]d(s,y)Q_{p(s),y}^* T_s v_s\), using `push` for
  \(Q\) and `change` for the nonstandard transfer \(T_s\).
* `Nonstandard` gives \(T_s v_s=c_s^{-1}\sigma_{p(s)}\). Here \(c_s\)
  is the nonstandard comparison constant, distinct from \(c[y]\).

Then with Levi representatives \(L\subseteq Y\) the conclusion is
\[
 \sum_{j\in J} i_j r_j
  = \sum_{y\in L} c[y] \sum_{b\in B} w_b Q_{b,y}^* \sigma_b .
\]
The inner sum is `lower`. None of the maps between the primed and
barred spaces needs an identification of their test quotients.

This is the distribution calculation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.8.2–4,
pp. 409–420. In particular the output precedes the use of ordinary
centralizer descent on p. 420. It isolates one step in comparing the
weighted germs of Arthur, *A stable trace formula III*, §3, pp. 30–31,
34–35. The geometric identities and the identification of the weights
with the matrix factors are hypotheses for applications.

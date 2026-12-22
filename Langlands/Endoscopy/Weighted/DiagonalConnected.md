# Connectedness by specialization to a branch point

For a diagonal chart \(D\) over a field \(K\) with finite index set,
suppose all \(b_i\) are nonzero and \(n>0\).
`DiagonalChart.connected` proves that the prime spectrum of the
coordinate algebra is connected. The proof uses the successive root
extensions from `DiagonalTower`. It does not require \(K\) to be
algebraically closed or \(n\) to be invertible in \(K\).

First, an open and closed map to a preconnected space has preconnected
source if some fibre has at most one point. Indeed, if a clopen set and
its complement are both nonempty, each has nonempty clopen image, hence
both meet every fibre.

Apply this observation to the map of spectra resulting from
\[
  A\longrightarrow A[Z]/(Z^n-r).
\]
The monic equation makes the extension finite free, so the map is
closed by integrality and open by flatness and finite presentation.
For any prime \(\mathfrak p\) containing \(r\), every prime over
\(\mathfrak p\) contains \(Z\). Thus a polynomial belongs to such a
prime exactly when its constant coefficient belongs to \(\mathfrak p\).
This proves uniqueness in that fibre. `preconnected_root` gives the
resulting preservation of preconnectedness.

In the step adjoining \(z_i\), choose \(t\) in an algebraic closure of
\(K\) with \(t^n=-a_i/b_i\). Choose roots for all remaining equations
at that value. `pointPrime` takes the kernel of evaluation at these
coordinates, producing the required prime of the smaller chart
containing \(a_i+b_i t^n\). Induction starts from the affine line.
Finally, injectivity of the ring map from \(K[T]\) gives a nonzero
coordinate ring and hence a nonempty spectrum.

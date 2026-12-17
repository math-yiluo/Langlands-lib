# The shifted packet formula for local intertwining

`Langlands.Endoscopy.Classification.LocalIntertwiningStatement` isolates the passage between the endoscopic formula and the occurrence sums used in the proof of Lemma 1.10.2. The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.6 p. 22 and §1.10 pp. 30–33. This is a derived normalization and support statement for the [local intertwining predicates](LocalIntertwining.md).

Fix the transfers `D`, operator data `R` and input `x`. Assume `D.ECR2 x`. For every presentation, word $u$ and full Schwartz–Bruhat test $f$, put

$$C(f)=\sum_{j\in\mathrm{Occ}(x)}\langle s_u,\pi_j\rangle_\psi\Theta_{\pi_j}(f),\qquad
T(f)=\sum_{k\in\mathrm{Occ}(x_0)}\operatorname{tr}\bigl(T_{u,c_k}\circ I_{c_k}(f)\bigr).$$

`traceSum` is $T(f)$ with the integrated action on the right, using the same Haar measure, residual occurrences and extended self-intertwiner as `R.value`. The finite-rank hypothesis here is on the integrated action. Write $d$ for the component index from `Kind.index`. The requested conclusions are as follows.

1. For all these tests, $d$ times `R.value` equals $T(f)$. When $f$ satisfies `Spectrum.Support` at $s_u$, every matching pair for `D.E` at $s_u+s_\psi$ gives endoscopic product $E(h)$ with $dE(h)=C(f)$. The matching relation uses the specified embedding and the ordered tensor of the two tests.
2. `R.ALIR x` is equivalent to `R.Compatible x` together with $C(f)=T(f)$ for all presentations, words and full tests.

The support condition in the first clause is at the unshifted representative because the Arthur element has determinant zero in additive coordinates. In the packet distribution the Arthur shift occurs twice and cancels. The second clause uses the full distribution expression included in `ALIR`. It assumes no existence of matching pure tensors and makes no assertion about scalar actions, multiplicity or disjointness.

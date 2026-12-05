# Smooth scalar tests for the two intertwining integrals

The weak integral tests against smooth linear functionals on the inducing representation. For the tensor product form \(H\) and tensor reindexing \(R\), `forwardPairingTest` uses \(u\mapsto H(v,Ru)\). Here \(v\) has an open stabilizer in the product Levi representation at the permuted parameter \(-\bar s\). Reindexing and the continuous equivalence from the embedded source Levi pull the stabilizer back to an open subgroup of the source Levi. Invariance of \(H\) under the two opposite twisted actions fixes the functional on this subgroup.

`reversePairingTest` uses \(v\mapsto \overline{H(v,z)}\). The conjugation makes this functional complex-linear. The open stabilizer of \(z\) for the action at the permuted parameter \(s\) pulls back to an open subgroup of the embedded target Levi. The same invariance fixes the reverse functional there.

`integral_weylPairing_forward` evaluates the forward scalar integral at an arbitrary ambient point \(k\) by using the test with \(v=g(wk)\). Left target radical invariance of \(g\) gives the same first slot for every inversion coordinate. The coordinate weak integral then gives scalar integrability and the pairing with \((Af)(wk)\).

`integral_weylPairing_reverse` uses \(z=R(f(k))\) and the weak integral for the inverse permutation at the point \(wk\). The reverse radical lies in the source unipotent radical, so its left translate leaves \(f(k)\) unchanged. The reverse intertwiner's evaluation point is \(w'wk\), for the inverse permutation's representative \(w'\). Commuting conjugation with the scalar integral gives the pairing in its original slot order.

The constructions use the tensor invariance and reindexing in `WeylPairingCovariance` and the scalar change of variables in `InversionWeakIntegral`.

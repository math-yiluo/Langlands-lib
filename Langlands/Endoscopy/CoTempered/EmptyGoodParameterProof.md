# Comparing the original parameters in degree zero after deletion

The proof of `emptyGoodParameter` identifies a single degree-\(b\) L-representation \(\beta\) by `badParameter`. Each good block has positive dimension, so the good multiset is empty. The inducing key's trace presentation and the block duality rule give
\[
 \chi_{\psi_0|_L}=\chi_\beta+\chi_{\beta^{c\vee}}.
\]
Evaluation at the identity gives the inducing degree \(2b\).

Remove the central segment images and their conjugate duals from the blocks at the ordinary key. Form a direct sum \(\tau\) from the remaining pieces, in their total degree. The trace at the ordinary key, the central identifications and the duality rule give the character of \(\tau'\) as that of \(\tau\) plus the paired central contributions. Complete reducibility gives the corresponding direct sum presentation by `parameterSum`.

Form another direct sum \(\rho\) from \(\tau\) and the paired pieces of \(m\). The segment comparison gives
\[
 \chi_{\phi_{\pi_0}}-\chi_\rho=\chi_\beta+\chi_{\beta^{c\vee}}.
\]
The degree comparison at the identity forces \(\rho\) to have degree zero, so its character vanishes everywhere. Character rigidity identifies the two original L-classes. Applying the tensor character formula and rigidity gives equality of the classes used for the gamma factors as well. The gamma factors therefore agree, and the denominator is nonzero sufficiently near zero away from the center. This proves the quotient assertion without using a direct sum formula for gamma factors.

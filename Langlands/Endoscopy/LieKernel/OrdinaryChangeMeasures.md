# The toral normalization ratio in the kernel change

Let $P,P'$ be Fourier kernels on the same group with possibly different pairings and additive characters, and $N,N'$ normalizations. The constants $b(x),b'(x)$ relate the respective self-dual Cartan measures to the torus measures by the local exponential. `Kernel.Normalization.ratio` defines

\[
 \kappa(x)=b'(x)/b(x).
\]

The ratio is positive at regular points by `ratio_pos`. The following consequences of the measure conventions are used to express the change of the ordinary comparison with a common scalar on each side. The comparison lemmas work over a nonarchimedean local field of characteristic zero.

## Different groups with compatible Cartans

For two kernels using the same character, `CompatibleAt.b_eq` shows that the two $b$ values coincide at points related by a compatible Cartan isomorphism $e$. Indeed, the additive Haar measure supplied by compatibility must be $b(x)\,dZ_x$ by uniqueness for the source Cartan exponential. Here `scaled_haar` uses positivity of $b(x)$. The Cartan isometry transports the self-dual measures exactly by `map_selfDualMeasure_pairing_of_modulus_eq_one`, with the identity as the auxiliary map of determinant one. On the target there are now two positive multiples of the same additive Haar measure matching the same torus measure. `WeylDensity.eq_of_exponential` equates their constants.

## Changing the Fourier data on one group

Suppose $dZ'_x=r(x)\,dZ_x$ with $r(x)>0$. Then `torus_measure_change` gives

\[
 dh'_x=c(x)\,dh_x,\qquad c(x)=b'(x)r(x)/b(x).
\]

Simultaneously scaling the original exponential relation by $c(x)$ gives exactly the new additive measure $b'(x)\,dZ'_x$. Uniqueness on the torus gives the equation.

Assume `KernelChangeStatement` and let $\tau$ relate the character pairings by $\psi'(B'(v,w))=\psi(B(v,\tau w))$. For regular $x,w$, `iHat_change_ratio` concludes

\[
 \widehat i_{P'}(x,w)=\frac{\kappa(w)}{\kappa(x)}\widehat i_P(\tau x,w).
\]

Use the positive Cartan scalars supplied by the change statement, and its kernel formula with the torus scalars just proved. The products $r(x)r(w)$ cancel from $c(w)r(x)/(c(x)r(w))$ by positivity.

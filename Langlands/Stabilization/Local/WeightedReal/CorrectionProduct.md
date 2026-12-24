# Products with a root correction

In the calculation of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue I*, II.1.5, pp. 194–195, the product of a root correction $r$
and the family $v$ of negative heights has value
$$
(rv)_M=\sum_{L\supset M} r_M^L v_L.
$$
`CorrectionProductStatement` gives the spectral identity for any second
smooth family $v$, provided the root correction itself is a family. It also
gives the same expansion for the restriction of the product to every face
$Q$. In this expansion the root set becomes the Levi root set of $Q$, and
$v$ on a Levi chamber $S$ is read at $Q\cup S$.

The correction uses `correctionFamily`, with a factor for each distinct
restricted root and half the imaginary parameter. The roots positive on
$Q$ contribute a common exponential equal to one at the spectral origin.
The remaining factors are intrinsic to the Levi. This explains why the same
$\rho$ and base $b$ occur in both formulas. `leviCorrection` computes the
value at zero using roots trivial on the indicated Levi space. The identity
concerns weights before integration and does not require a choice of Haar
measures on the groups.

# A normalized split grade on an affine line

This is a specialization of the normalization in AGIKMS v3, §1.7, pp. 24–25 and the Whittaker equation of Theorem 1.8.1, p. 27. It uses the split calculation of §2.6, pp. 52–53 and the scalar cancellation of §2.2, Lemma 2.2.1, p. 39. The result concerns the single character grade with trivial radial exponent in the pinned split chart. Its analytic inputs are explicit.

Let $P$ be minimal, $\sigma$ an irreducible unitary representation of its zero Levi and $\ell$ a nonzero continuous functional with the prescribed norm-one diagonal character. For the real case require $\nu_z(H)=z$ and $c^2=|a|$. For the complex case require $\nu_z(H)=2z$ and $c=\|a\|$. Here $a$ specifies the additive character and $c>0$ scales the corresponding root measure. The character datum $d$ satisfies $d.\mathrm{exponent}=0$. For its single grade $A$, write
$$
 r(z)=A.\mathrm{inverseArthur}(z)=\frac{L(z)}{\epsilon(z)L(1+z)}.
$$

`OperatorLine` assumes a complex affine line of parameters and a preconnected parameter set containing zero and a point $s$ with $0<\Re\nu_s(H)<1$. In a punctured neighborhood of $s$ the unnormalized family $J_z$ realizes the integral with the pushed forward root measure. In a punctured neighborhood of zero the normalized family satisfies $N_z=r(z)^{-1}J_z$. `HilbertTests` imposes meromorphy for the tested unnormalized family, continuity at zero for the tested normalized family and continuity of the value of $N_0$ from the smooth source to the Hilbert target. No functional equation is part of `OperatorLine`.

Given `CuspidalJacquetExistence`, `real_whittaker` and `complex_whittaker` prove `PreservesJacquet`. This gives nonvanishing entire Jacquet families on the two models, for the same $\ell$, with
$$
 \Omega'_{w\nu_0}\circ N_0=\Omega_{\nu_0}.
$$
`PreservesJacquet.equation` gives the same linear map equality for any families with this integral normalization, by uniqueness of continuation.

The proof of `specialize` applies the minimal inducing lemmas to both representations and obtains the families by `exists_family`. The field-specific proofs supply the strip identity from `real_coefficient` or `complex_coefficient`. Continuity of the line keeps nearby parameters in the strip, and uniqueness of integral realizations identifies $J_z$ there. The single grade has the same direct and dual reciprocal L-values at one. Inversion fixes the real parity and negates the complex weight without changing its absolute value. Thus `SpectralStep.product_limit` gives $\gamma(z)r(z)\to1$. Eventual nonvanishing of $r$ converts the inverse normalization to $J_z=r(z)N_z$ without division at zero. Compactness of the zero Levi gives finite dimensionality, so `EntireJacquet.finite_line` and `Chamber.line_whittaker` apply. This argument constructs neither the general cuspidal continuation theorem nor the operator families satisfying the analytic tests.

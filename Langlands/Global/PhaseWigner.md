# Wigner transform for the positive Fourier pairing

Write $F$ for `phaseFourier` with measure $\mu$ and pairing $b$. The
auxiliary transform `phaseWigner` is

$$W_f(z,w)=\int \overline{f(x)} f(z-x)b(x,w)\,d\mu(x).$$

Here $z$ is twice the center of the two arguments of $f$. Using $x$ in
the character keeps the formula meaningful on an additive group without
division by two. This variant of the overlap integral in `PhaseAmbiguity`
is chosen to recover a pointwise estimate when Fourier inversion holds for
the reflected product at $z=2x$. In that case $|f(x)|^2$ is bounded by the
integral of $|W_f(2x,w)|$ in $w$.

The transformation formulas follow from `phaseFourier` by substitution.
A normalized additive change of variables acts on frequency by the dual
inverse, assuming the displayed integral and pairing identities in
`phaseWigner_change`. A quadratic factor $q$ with
$q(z-x)=q(z)q(x)b(x,Tz)^{-1}$ sends $W_f(z,w)$ to $q(z)W_f(z,w-Tz)$.

For a symmetric biadditive pairing, invariant measure under translation and
negation, and measurable integrable $f,Ff$ satisfying inversion, one has

$$W_{Ff}(z,w)=b(w,z)W_f(w,-z).$$

Expand $Ff(z-x)$ and interchange integrals, using the product of the
integrable magnitudes as majorant. Inversion in $x$ gives
$\overline{f(w-y)}$ in the remaining integral. Changing variables
by $y\mapsto w-y$ gives the formula. Thus the elementary integral triangle
inequality for $W_f$ also gives a bound in the frequency variable by the
convolution of $|Ff|$ with itself at $-w$.

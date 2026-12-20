# Fourier kernels for twisted compact picture orbits

Take `CompactInductionCoordinates` with parabolic coordinates $(z,t)\in Y\times E$
and product measure $\eta\times dt$, where $E$ is a finite-dimensional real
inner product space. For a weight $\delta$ and a measurable family of
isometries $\sigma_z$, `fourierInducingAction` is

$$e^{-2\pi i\langle t,\xi\rangle}\delta(z,t)\sigma_z.$$

`SmoothInductionSlice` gives a smooth compactly supported scalar function
$g$ of the ambient coordinates and $t$, satisfying

$$g(A_{xy}i(z)+b_{xy},t) = f(k(x)^{-1}j(y,z,t))\delta(z,t).$$

Here $i:Y\to V$ gives the fibre coordinates and the affine maps from $V$
vary continuously with the two compact coordinates. The slices as functions
on $V$ must vanish off a common compact set whose preimage under $i$ has
finite measure. `nonempty_of_extension` derives this support property from
continuous left inverses of the linear parts and finiteness on inverse
images of compact sets.

`model` uses `SchwartzModelKernel.ofFourier` on $g$. The map `fibre` uses
`compactFibreIntegral` with $i$ and $\sigma$. Given integrability of the
row acting on a vector, `row_eq` separates the $t$ integral by Fubini,
identifies it by `Real.fourier_eq'`, and evaluates the resulting fibre
operator by `compactFibreIntegral_apply`.

`integral_eq` proves equality of the two integrated rows for a covariant
orbit. Integrability in the uniform norm gives integrability after
evaluation and measure-preserving pullback. Consequently, almost every
inner row satisfies the integrability needed in `row_eq`. For continuous
compactly supported tests and an orbit continuous in the uniform norm,
`integrated_eq` combines this with `integrated_row_of_continuous` to
identify the embedded integrated group action almost everywhere. The
extension of the weighted scalar test and the orbit covariance are inputs
to this identification.

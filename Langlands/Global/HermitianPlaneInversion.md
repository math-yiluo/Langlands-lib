# Fourier inversion on the extended Hermitian space

`IsPlaneRowTest e f` requires continuity, integrability for `planeHaar e`,
and row domination in basis $e$. The last property bounds finite
denominators on the support and gives rapid decay in the real coordinates.
Row Schwartz–Bruhat tests satisfy these conditions. Modulation by a section
of `adelicPlanePairing` preserves them because that section is continuous
and has absolute value one.

Let the rational coefficient algebra be finite dimensional and simple, and
let the diagonal entries be symmetric units for its involution. Write $P$
for the adelic character pairing, $T$ for the transform with kernel $P$,
$\Gamma$ for the rational vector lattice, and $\mu$ for `planeHaar e`.
For a row test, `hasSum_planeShift` reindexes `hasSum_rowShift` using the
dual coordinates from `HermitianPlanePoisson`. If $Tf$ is absolutely
summable on $\Gamma$, this gives

$$
\sum_{\gamma\in\Gamma} Tf(\gamma)P(x,\gamma)
=\sum_{\gamma\in\Gamma} f(\gamma-x).
$$

With absolute summability on every translate of $\Gamma$, the same argument
applies to each modulation. Translating under the integral gives
`hasPhasePoisson_plane`, extending `hasPhasePoisson_frame` from triples.

If $Tf$ is also integrable, `integral_planeFourier` applies
`integral_phaseFourier_eq_zero_eval` to recover $f(0)$. Orthogonality here
uses that $P$ is trivial on pairs of lattice points and separates nonzero
lattice vectors. `planeFourier_inversion` proves the full formula

$$
\int Tf(y)\overline{P(x,y)}\,d\mu(y)=f(x).
$$

As in `frameFourier_inversion`, translating the input by $x$ multiplies the
transform by this conjugate character. The two orders of modulation and
translation differ by the nonzero constant $P(x,y)$. Cancelling it in
shifted Poisson summation gives the identity needed to apply inversion at
zero to the translated input.

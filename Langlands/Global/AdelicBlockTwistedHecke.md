# Spherical convolution on twisted adelic cuspidal sections

Let $\varphi$ be a section of a cuspidal datum with block sizes $d_i+1$.
`eventually_datumSection_spherical` deduces right invariance under the inserted
local spherical subgroups outside a finite set from the open subgroup fixing
the section.

At one such place $v$, `IsBlockHeckeWeight` requires the scalar weight $w$ to
be right spherical there and to satisfy $w(pg)=w(p)w(g)$ for adelic parabolic
$p$. Its restriction to the inserted local parabolic must be the product of
the unramified determinant characters with specified parameters $z_i$.
`IsBlockHeckeWeight.standard_integral` assumes presentations of the cuspidal
blocks with irreducible admissible components and $v$ outside each exceptional
set. For each standard Hecke element, convolution of $\varphi w$ at every
adelic argument has the scalar for the multiset union of the local block
spectra scaled by $z_i$.

The proof uses the decomposition $g=p k \iota_v(x)$ of
`AdelicBlockLocalTensorSlice`, with $k_v=1$. The weight at $p k \iota_v(y)$
acquires exactly the local character when $y$ is multiplied on the left by
a parabolic element. This follows by commuting its insertion past $k$ and
applying the left transformation law twice. Scaling the local tensor slice by
this weight gives normalized twisted covariance and preserves right invariance.
The local multiplicity equivalences of the block presentations give separating
intertwiners by `separating_blockTensor_of_multiplicity`. Apply
`standard_integral_twistedSection` with the spectra from
`hasSphericalSpectrum_padicObject` and evaluate at the parabolic factor $p$
using `parabolicTensorEvaluation_localTensorSlice`. This calculation uses
only the stated transformation laws of the weight.

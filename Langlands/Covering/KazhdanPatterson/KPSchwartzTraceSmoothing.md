# Uniform smoothing from a Schwartz operator field

`KPCompressedSmoothing.of_schwartz` compresses a fixed trace-class operator
$S$ on a complex Hilbert space and a Schwartz field $f(x)$ of bounded
operators on that space separately to each closed subspace $W_i$. The
argument is internal to the estimate in `KPCompressedTraceSeries`.

Compression decreases the operator norm by the contractivity of the
orthogonal projection. For every natural $q$, Mathlib's
`SchwartzMap.one_add_le_sup_seminorm_apply` at derivative order zero thus
bounds $(1+\|x\|)^q\|P_i f(x)|_{W_i}\|$ by one finite combination of
seminorms of $f$ independent of $i$. On each vector the compressed field
is continuous, which gives the required almost everywhere strong
measurability on the finite-dimensional parameter space.

For pairwise orthogonal subspaces and an additive Haar measure, let $B_i(x)$
be weakly measurable up to null sets with norm at most $b(1+\|x\|)^p$
almost everywhere, uniformly in $i$. `traceSummable_schwartz` takes
$q>p+\dim E$ in `KPCompressedSmoothing.traceSummable`. This proves trace
class almost everywhere, integrability of each trace, and summability of
its absolute integrals across $i$ for
$$B_i(x) (P_i f(x)|_{W_i}) (P_i S|_{W_i}).$$
`traceSummable_fourier` takes $f$ to be the Fourier transform of a smooth
compactly supported operator field on a real Euclidean space. It uses
Mathlib's Fourier transform on Schwartz functions and its agreement with
the ordinary transform. The Fourier transform uses Euclidean volume even
when another Haar normalization is used to integrate traces.

The estimates presuppose the given factorization and growth control.
They do not assert that a given automorphic test admits such factors.

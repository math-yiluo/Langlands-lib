# Lifting the scalar factor into the adelic center

For an abelian multiplicative group $U$ define `kpTraceCentralScalars U n r c`
by the condition $a^{r-1+2rc}\in U^n$. This is the inverse image of the
subgroup of $n$-th powers under an integer power map. Homomorphisms take
this subgroup into the corresponding subgroup in the codomain.

## Centrality

Suppose $r>0$. Over a field in which $n$ is nonzero, consider a cover with
the Kazhdan–Patterson torus law for a skew pairing and coefficients killed
by $n$. Every lift of a scalar satisfying this condition is central.
Indeed, `scalarLift_mem_center_iff` in `CoverCenter` reduces centrality to
membership of the constant tuple in the torus radical. Pairing its
scalar raised to $r-1+2rc$ against any element gives an $n$-th power in
the coefficient group, hence one. This direction requires no nondegeneracy
hypothesis on the pairing.

For the number field cover, `WeilHilbertSymbol.localScalarLift_mem_center_of_power`
applies this argument after transport to Bruhat coordinates, using the
prescribed values of the Steinberg defects. For an idelic scalar satisfying
the condition, choose restricted local lifts of its adelic lift and of an
arbitrary second element. Each component of the first lift is central by the
local result, since evaluation of ideles preserves the scalar condition.
The two families commute, and so do their images in the adelic cover.
This gives `WeilHilbertSymbol.adelicScalarLift_mem_center_of_power`.
In particular rational scalars satisfying the condition map into the
adelic center under any homomorphic rational splitting.

## Application to regular elliptic elements

Let $K$ contain a primitive $n$-th root of unity, with $n>0$, and let $g$
be regular elliptic over $K$. Assume that at almost all finite places $g_v$
is a scalar satisfying the stated power condition times an $n$-th power.
Then `WeilHilbertSymbol.exists_rational_central_mul_pow_of_eventually` gives
$g=a x^n$ rationally, with $x^n$ regular elliptic and the lift of $a$
central in the whole adelic cover. The factorization also holds after
applying the splitting. This follows by `exists_central_mul_pow_of_eventually`
in `KPTraceCentralPowerDescent` and the rational case of centrality above.

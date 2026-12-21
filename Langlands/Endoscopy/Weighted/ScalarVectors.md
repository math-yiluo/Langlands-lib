# Galois compatibility of extended simple root vectors

Let $F\subset E\subset L$ and $F\subset K\subset L$ be two towers of fields
with the same composite. For an affine group $G$ locally of finite type over $F$,
`ScalarPinning.extendVector` extends a vector of $G_E$ to $L$ and then takes the
differential of the canonical comparison $(G_E)_L\simeq(G_K)_L$.

`kernel_groupIso` identifies the two ways to view an $L$-valued tangent point
as a point of $G$ over the dual numbers. It applies
`Lie.kernelBaseChange_groupTowerIso` to both towers and cancels the differential
of the first tower isomorphism with that of its inverse. Applying this to
$1\otimes x$ and using naturality of the Lie kernel comparison gives
`kernel_extendVector`. On the original group the map is just the change of
coefficients along $E\to L$.

Hence if $\sigma\in\mathrm{Aut}_F(E)$ and $\tau\in\mathrm{Aut}_K(L)$ commute
with the given inclusion $E\to L$, `galois_extendVector` intertwines their
semilinear actions. The proof checks the two composites of coefficient maps
on tangent points and uses injectivity of the kernel comparisons.

When $L/E$ is algebraic, `rootVector` identifies the chosen vectors of the
extended pinning with the images of the original vectors by using
`ScalarPinning.vector` and the kernel formula. Combining equivariance with the
transport of simple indices and the base in `ScalarCharacter` proves `preserves`.
For nonarchimedean local fields $F,K$ with $E,L$ their respective separable
closures, `compatible` assumes that each $\tau$ has a compatible $\sigma$
with the same image in the prescribed finite quotient. It applies `preserves`
and the character identity `ScalarPinning.action` to transfer both clauses of
`RationalKostant.Compatible` to the extended pinning and coordinates.

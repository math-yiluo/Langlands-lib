# Weil normalization on products of line isometries

Suppose $p$ is a continuous open homomorphism from a similitude slice to
an abelian group with Haar measure $\delta$. Let $j$ be injective coordinates
as in `HasSliceMultiplierCoordinates`. For a set $C$ of finite multipliers,
`frameMultiplierMass` is the mass under $\delta$ of the inverse image by $j$
of $\{1\}\times C$. This definition only uses the target measure and the
coordinates, so two maps with the same target data use the same function.

Fix a line with adjoint involution equal to the involution of the slice.
Given the product Haar data on the slice and the Weil data on the kernel,
`IsFrameAdjoint.exists_frameLineFactorization` gives a finite adelic line
Haar measure $\rho$. The transport of the kernel measure to the adelic line
is `frameLineProduct`, with the prescribed real restriction and finite factor
$\rho$. For each nonzero level of each stable order, let $D$ be the finite
similitude congruence subgroup. The measure of $D$ equals the product of
$\rho$ on its preimage in the finite line and `frameMultiplierMass` on its
finite multipliers. The latter factor is positive and finite.

First, uniqueness up to scale of Haar measure gives the product formula on
the line, absorbing the scale into the finite factor. Take a nonempty open
set $U$ of positive finite mass inside the open image of `realInclusion`.
For $g\in U\times D$, right translation in the kernel by $(g_1,1)$ identifies
the fiber through $g$ with the part of the rectangle in the kernel. Indeed,
multiplication on the right by $g_2$ preserves membership in $D$. Thus all
fibers have the same mass, the real mass of $U$ times the finite preimage mass.

Apply `OpenImageKernelWeilData.measure_eq_mul_of_constant_fiber_mass` and
cancel the real mass. By `HasSliceMultiplierCoordinates.image_prod`, the
image of the rectangle gives exactly the multiplier set used in the formula.
It is open and nonempty, and it is compact since one obtains the same image
with $U$ replaced by the singleton identity. Finally,
`isCompact_isOpen_congruencePoints` and `congruencePoints_eq_orderCongruenceSubgroup`
allow this argument for every principal congruence subgroup in the statement.

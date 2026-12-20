# Signs for the total cup ring

`Langlands.Ngo.Support.CupSignStatement` concerns the ring `cupRing ℓ X`
for a separated finite type scheme $X$ over a field of positive
characteristic distinct from the prime $\ell$. For classes of degrees
$i,j\in\mathbb Z$, let $a,b$ be their images under the homogeneous
inclusions into the ring. The assertions are

$$
 ab=(-1)^{ij}ba,\qquad a^2=0\quad\text{if }i\text{ is odd}.
$$

The sign acts as an integer unit on the additive group. The product
applies the right factor first and then the shifted left factor. The
second assertion uses characteristic-zero coefficients even for $\ell=2$.

This is an auxiliary cohomological calculation for the exterior algebra
and action arguments of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §§7.4.3 and 7.5.1, pp. 118 and 122. It concerns ordinary cup
products. The Pontryagin multiplication in §7.4.3 requires a separate
comparison. The sign comes from interchanging two shifts in the tensor
product of complexes, as in `CategoryTheory.MonoidalCategory.shiftProduct_comm`.

# Detecting a restricted root by a coroot sum

The separation of logarithmic germs in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.1,
pp. 276–278 and II.4.6, pp. 306–307 motivates this construction.
It is a geometric step in the argument described in `LeviSeparation`
for the range of the size bound in I.6.1, p. 157.

Write $R$ for the ambient roots, $U$ for a Levi flat and $\pi$ for
orthogonal projection onto $U$. For $a\in R$ with $\pi a\ne 0$,
`LeviRootCoordinates.lengthFiber` selects all $b\in R$ of length
$\|a\|$ with $\pi b=\pi a$. Denote this set by $B$. Then `corootSum` is

$$
u_a=\frac{2}{\|a\|^2}\sum_{b\in B} b.
$$

Every root reflection defining the flat preserves the length and
projection of each root and permutes $B$. Thus the sum belongs to
$U$ by `sum_mem`. Projecting gives
$u_a=(2|B|/\|a\|^2)\pi a$. In particular, pairing $u_a$ with $\pi c$
for any root $c$ gives the sum of the integral Cartan pairings of $c$
with the coroots of $B$. On $\pi a$ the result is

$$
0<2|B|\frac{\|\pi a\|^2}{\|a\|^2}\le 2|B|\le |R|.
$$

The first inequality uses $a\in B$, the second uses contraction under
orthogonal projection and the last uses disjointness of $B$ and $-B$.

`exists_integral_vector` applies this construction to each nonzero
character of `LeviRootCoordinates`. Injectivity of the real coordinate
map ensures that its representing root has nonzero projection.
The bound makes the positive integral pairing nonzero modulo any
prime greater than $|R|$. Choosing a single direction for all characters
and separating constants along it require further arguments.

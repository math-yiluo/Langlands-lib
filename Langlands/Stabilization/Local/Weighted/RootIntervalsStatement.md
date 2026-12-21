# Integer intervals on restricted root rays

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.8(4), printed p. 206, describes the restricted roots for a
maximal proper Levi after rational scaling. The partition by indivisible
roots also enters II.1.4(2), p. 192 and II.1.5, pp. 195–196.
`RootIntervals` states a common Euclidean form of these facts. For (4)
use the scaled absolute roots, whose root system and Levi flat properties
are the subject of `RootScalingLaws`.

For a finite crystallographic root system $R$ and a Levi flat $a$, let
$T$ be the set of distinct nonzero projections to $a$. `indivisibleRoots`
retains the elements that are not integer multiples of order greater than
one of other members. Every member of $T$ is a positive integer multiple
of exactly one such $\beta$. On its positive real ray the roots are
exactly $\beta,2\beta,\ldots,N\beta$ for a unique $N>0$. In relative
rank one the two indivisible roots are $\pm\beta$, and the same bound
works for the two signs. Relative rank is the dimension of $a$ minus
that of the common kernel of $R$.

The additional subtraction assertion explains why there are no gaps.
For distinct restricted roots with positive inner product one can choose
lifts having positive inner product. Indeed, the average of the lifts of
one projected root is fixed by all reflections in roots vanishing on $a$.
It therefore lies in the Levi flat and equals the prescribed projection.
Subtract the two chosen lifts using the crystallographic root property
and project. Subtracting a shortest root on a fixed ray then gives the
interval description.

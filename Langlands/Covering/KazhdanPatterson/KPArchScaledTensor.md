# Descent of scaled convolution powers from a finite product

`IsPowerTensor q f F` says that for every index $j$ the pullback of $F_j$ along
$q$ is the product of the $f_{i,j}$ in their respective variables. Index zero
represents the first convolution power.

In `exists_scaled_tensor`, $q$ is a proper surjective group homomorphism from
a finite product of second countable locally compact Hausdorff groups onto
another such group. Fix Haar measures $\mu_i$ and $m$ on the factors and
target. There is a positive constant $c$ depending only on these data such
that if each local family is an `IsScaledPowerFamily` with scale $a_i$ and
the families descend to $F$, then $F$ is one with scale $c\prod_i a_i$.
This provides a common normalization for families of archimedean test
functions whose cutoff radii can vary.

The proof uses the pushforward of the product Haar measure. It is Haar by
properness and surjectivity, and $c$ is the factor converting it to $m$.
Continuity descends by the quotient map property. The support at index zero
is contained in the image of the product of the local closed supports, and
the inversion identity follows from conjugation of a finite product. Pulling
the convolution of $F_0$ and $F_j$ back to the product reduces the integral
to the product of the local convolutions by Fubini. This gives the stated
scale in one step, and induction gives its $j$th power for $F_j$.

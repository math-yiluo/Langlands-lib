# Comparing local insertions modulo the closure

`Langlands.Stabilization.Ordinary.Local.torusNormVanishing` proves
`TorusNormVanishingStatement`. This is a norm argument for the vanishing
criterion motivated by Arthur, *A stable trace formula III*, §8, Lemma 8.1,
pp. 118–124.

Write $P$ for the image under localization $L$ of the invariant principal
tensors and $H$ for its closure. By `torusNormClosure`, every adelic tensor
$y$ satisfies $L(Ny)\in H$. Here the continuity and the kernel condition on
idèles away from the specified places are used.

For either $i=g$ or $i=h$, equality of the two images of the Tate class
allows `ideleNormComparison` to write $f_D(x)-i_D(x)$ as a principal
invariant tensor plus a norm. The proof lifts that equality to the subtype
of invariants and applies $L$. The first summand lands in $P$ and the second
in $H$. Using the common preimage $x$ from the coordinate hypothesis at $t$
gives $(t,-t,0,0)$ and $(t,0,-t,0)$ in $H$.

Finally the norm of the invariant tensor $f_D(x)$ is $|G|f_D(x)$, since
every term of the sum is $f_D(x)$. Applying the same norm approximation
gives $(|G|t,0,0,0)\in H$. The positive integer $|G|$ is thus a common
exponent for the images in the quotient. `threePlaceExponent` now applies
to the stated regular sets, point of $H$, continuous functions, oddness and
sum identity. The proof requires the prescribed local maps and their
cohomological and coordinate compatibilities as inputs.

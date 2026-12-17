# Extension stability along perverse truncations

Let $X$ have finite type over a finite field or an algebraic closure
of a finite field, with $\ell$ invertible. The noetherian topology is
given explicitly. Write $t$ for the middle perverse structure on
bounded constructible complexes.

`PerverseExtensionsStatement` first identifies the factors of the
truncation filtration of $K$ with the objects `piece` defined using
degree zero truncations after shifting. For every integer $i$ there
is an isomorphism

$$
t^{\ge i} t^{\le i} K \simeq {}^p H^i(K)[-i].
$$

Suppose a property $P$ contains zero and is stable under isomorphisms
and extensions in distinguished triangles. If $P$ holds for all
${}^p H^i(K)[-i]$, then it holds for $K$ and for both $t^{\le n} K$
and $t^{\ge n} K$ for every integer $n$.

This is the bounded filtration argument in the sufficiency direction
of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque
100 (1982), Theorem 5.4.1, p. 141. The formulation isolates the part
that uses only extension stability of a property. In particular it
applies to the arithmetic weight bounds once their extension stability
is known. The hypothesis tests the objects after shifting back into
their degrees, so it requires no shift invariance of $P$.

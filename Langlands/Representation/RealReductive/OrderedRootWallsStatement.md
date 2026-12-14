# Reversing the signs of finitely many distinct rays

`Langlands.RealReductive.OrderedRootWallsStatement V ι` is an internal linear algebra lemma for passing from a positive system of roots to its negative. Let $a_i$ be a finite family in a real vector space, strictly positive under a real linear functional $f$. Assume no two different indices give positive multiples of each other.

There is an ordering $e$ of the family, a sequence of functionals $c_k$ starting with $f$, and wall functionals $d_i$ indexed by the positions in the ordering, starting at zero. The data are packaged as `OrderedRootWalls`.

* $c_k(a_{e(j)})$ is negative for $j<k$ and positive for $j\ge k$.
* $d_i(a_{e(j)})$ is negative for $j<i$, zero at $j=i$, and positive for $j>i$.

Thus consecutive sign patterns differ just at the indicated ray. The result uses only the separation of finitely many distinct points by a linear functional over an infinite field.

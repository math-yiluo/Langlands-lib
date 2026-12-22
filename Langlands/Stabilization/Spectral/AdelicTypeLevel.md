# A uniform outside level for fixed compact types

`AdelicTypeLevelStatement` concerns a twisted adelic group with compact
subgroup `K.full D` and a pair `T` of finite-dimensional compact
representations. There exists a finite set of finite places such that for
every finite enlargement $V$ both assertions hold.

* Every test in the two type spans is left invariant by the subgroup with
  identity coordinates at infinity and in $V$, and level `K.L` elsewhere.
* In every twisted representation whose trace is nonzero on some such test,
  the underlying ordinary representation has a nonzero vector fixed by
  this subgroup.

The choice of places is uniform over the entire test space of these types
and over the representations. Left invariance alone puts no support
restriction on the omitted factors of a test.

This is an auxiliary statement for the passage between compact types in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.3, pp. 1207–1208, and the level used to test spectral
transfer in X.5.7, p. 1216. It isolates the uniform ramification bound
needed when working with the adelic type spans in `AdelicCompactTypes`.

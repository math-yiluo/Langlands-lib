# Normalized local Lie families after scalar extension

Let $C$ be a local Levi over $F$ and $U$ a normalized family for
$C$. Consider an algebraic extension $K/F$ of nonarchimedean local
fields with compatible embeddings of their separable closures. Assume
the unramified quotients are compatible as in `LocalLevi.scalarExtension`.
The pinning on $C$ is integral, and we assume the pinning on the
extended Levi is integral as well.

`LocalLieFamily.scalarScale` transfers the integer assigned by $U$ to
each simple root along the bijection `ScalarPinning.simple`. This
construction is derived from the extended pinning. It retains exactly
the scale equality required by `LocalLieFamily.scalar_pinned_conjugate`.

`LocalLieFamily.exists_scalar_normalized` constructs a normalized family
on the extended Levi with these scales, given also a residue field
algebra structure over the original residue field. To prove invariance,
lift the action of each upper Galois element to a compatible lower
element on the original separable closure. `ScalarPinning.index`
identifies the resulting permutations of simple roots. The old
invariance then gives the new one. The maps of separable closures and
residue fields carry the two unit conditions to the corresponding unit
conditions upstairs because ring maps preserve integer casts.

The local Lie family assembly theorem now applies to the rational
pinned representatives and the Levi height theorem over $K$. It gives
the prescribed scales and standard measures. Quasi-splitness of both
groups persists under algebraic extension, so the two integral
conditions complete the normalization.

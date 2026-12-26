# The fixed subgroup of a torus with a permutation basis

`FixedKernelStatement` gives the universal property of the fixed subgroup of an automorphism of a commutative group scheme over a field. If the group becomes a split torus over an extension $K$ and pullback by the automorphism permutes a basis of its character lattice there, the full fixed subgroup is a torus, and its inclusion identifies its $K$-points with the fixed points.

## Construction

For an automorphism $\theta$ of $T$, `FixedTorus.subgroup` is the scheme kernel of $\theta-1$. The group law on homomorphisms is written additively. For each commutative group scheme $U$ over the base field, $f:U\to T$ factors uniquely through `FixedTorus.inclusion` precisely when $\theta f=f$. The fixed point assertion uses `FixedTorus.Model` with this inclusion.

## Origin

The connectedness step in Kottwitz and Shelstad, Proposition 2.2.3, allows the full fixed subgroup to serve as the torus of the refined invariant. The criterion here isolates the lattice argument behind this step. In a permutation basis the relations in the character group of the kernel just identify basis elements in each cycle, so the resulting group is free. The criterion does not require a particular root system. Applying it to the maximal torus of a simply connected semisimple group requires exhibiting the permutation basis, for instance from a stable set of simple coroots by duality.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §2.2, p. 5, Proposition 2.2.3, beginning of the proof.

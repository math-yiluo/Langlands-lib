# Topology of the inverse limit of the finite levels

In Kaletha, *Rigid inner forms of real and p-adic groups*, §3.1, a point of `u(K)` is a
compatible family in the product of the finite discrete groups `u_{E/F,n}(K)`.
`Langlands.Endoscopy.Rigid.LevelTopology` uses `LevelU i`, `transitionU` and `U F K`
from `Langlands.Endoscopy.Rigid.Gerbe` for a Galois extension `K/F`.

For each `h : i ≤ j` the condition `transitionU h (x j) = x i` defines a closed set.
Their intersection is the subgroup of compatible families (`isClosed_uSubgroup`).
The finite levels are compact by `Langlands.Endoscopy.Rigid.LevelTransition`, so the closed
subgroup of their compact product is compact (`compactSpace_U`).

`continuous_levelProj` follows by restricting a coordinate projection. The Galois action
on the limit is coordinatewise, which gives `levelProj_smul` by definition.

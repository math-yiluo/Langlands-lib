# Functoriality of the global norm kernels

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.8, pp. 57–58, extends the cocharacter
functor from tori to reductive groups. `reductivePlusMap` gives the map
on the global cocharacter groups for a commuting square of quotient
maps. `torusToReductivePlus` gives the corresponding map from a torus
pair.

For an equivariant map of coefficient pairs, the induced map on divisors
commutes with translation, hence with each finite norm. It also commutes
with direct image to the absolute orbits, as can be checked on a divisor
supported at one position. To map a member of `globalNorm`, enlarge its
level to a common splitting level for both actions. `Index.normImage_mono`
ensures the class still has a norm-zero representative there. The two
commutations then give `CocharacterData.Hom.mapPlus_mem_norm`.

Restricting the map on absolute classes gives `CocharacterData.Hom.mapNorm`.
Identity and composition follow on representatives from the corresponding
identities on finitely supported functions. `reductivePlusMap_id` and
`reductivePlusMap_comp` use the functor laws of the algebraic fundamental
group to specialize this calculation. For the map out of a torus,
`torus_globalNorm_eq` identifies torsion with the union of norm kernels.
The resulting map is independent of the admissible tower since the tower
enters only in a proof of inclusion. Both kinds of maps agree with the
coefficient maps on ambient torsion after applying `reductiveToTor`.

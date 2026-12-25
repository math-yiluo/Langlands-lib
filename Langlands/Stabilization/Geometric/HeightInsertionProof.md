# Proof of the height comparison

`heightInsertion` proves `HeightInsertionStatement` in
`Langlands.Stabilization.Geometric.HeightInsertion`. The height and
component conventions come from Arthur, *A stable trace formula I.
General expansions*, §1, pp. 12–14 and §4, pp. 53 and 56.

The module also proves the coordinate and height lemmas used on the way,
stated for every global component \(i\) and finite set of places \(V\):
`GlobalKGroup.atPlace_insertComponent`,
`GlobalKGroup.atPlace_insertComponent_of_notMem`,
`GlobalKGroup.insertComponent_injective`,
`GlobalKGroup.insertComponent_mulSingle`,
`GlobalKGroup.characterLogHom_insertComponent` and
`GlobalCentralTorus.domain_indices_explicit`.

## Recovering local coordinates

For \(v\in V\), evaluating `GlobalKGroup.insertComponent` at \(v\)
gives `ComponentLocalization.toPlacePoints` applied to the \(v\)-coordinate
(`GlobalKGroup.atPlace_insertComponent`). The map `toPlacePoints` is a
composite of three maps. The coefficient change defining the last map has
a left inverse from the inverse isomorphism of algebras. The other two maps
are equivalences on points, one from the local component isomorphism and
the other from base change. Thus each local map is injective. Evaluating
at all \(v\in V\) proves injectivity of insertion
(`GlobalKGroup.insertComponent_injective`). At a place outside \(V\) the
value is \(1\) (`GlobalKGroup.atPlace_insertComponent_of_notMem`).

## Comparing the homomorphisms

By `MonoidHom.pi_ext`, it suffices to compare the two homomorphisms
on tuples supported at a single place \(v\). This step applies also
when the component groups are noncommutative. The coordinate formulas
and adelic extensionality identify insertion of this tuple with
`AdelicGroupPoints.ofPlace` applied to its one local value in the
completion model (`GlobalKGroup.insertComponent_mulSingle`). Its adelic
logarithm is the local height `GlobalKGroup.localHeight` by definition.
The product defining the finite height reduces to this same term since
all other factors are \(1\). This proves
`GlobalKGroup.characterLogHom_insertComponent`. The logarithm of a point
in a compact subgroup vanishes by `characterLog_eq_zero_on_compactSubgroup`,
giving the formula after right multiplication as well.

## Domains

Taking inverse images of the central height range under the equal
homomorphisms gives the subgroup identity. When \(V\) contains all
archimedean places, `GlobalKGroup.oneToOne` identifies the chosen lift
of the tuple of local indices with the original component. Transport
of the subgroup then reduces to the identity
(`GlobalCentralTorus.domain_indices_explicit`). For zero central height range the
adelic inverse image is the kernel of the logarithm, which
`characterLogHom_ker` identifies with the norm-one subgroup.

# Maps on the reductive lattice and comparison with tori

This module develops the lattice calculations used to prove uniqueness in Kaletha, *Rigid inner forms of real and p-adic groups*, §4.2, Step 3. The map constructions are consequences of the definitions in `Abelianized` and the functoriality of the algebraic fundamental group.

## A commuting square

For two valid objects, write \(A\) and \(B\) for the maps on algebraic fundamental groups induced by \(f:G\to G'\) and \(b:\bar G\to\bar G'\). Suppose \(q\) and \(q'\) are the quotient maps and \(bq=q'f\). Functoriality gives the analogous square on fundamental groups. Equivariance and the square send the image of the augmentation submodule of \(\pi_1(G)\) into the corresponding image for \(G'\). Thus \(B\) induces `mapPlus`. If \(A\) is surjective, every generator of the target augmentation image lifts. In this case injectivity of \(B\) implies injectivity of `mapPlus`.

`mapTor` assumes \(B\) is surjective. A level whose subgroup acts trivially on the source of \(B\) works on its target too. Equivariance transports the vanishing of the norm at that same level. This gives the map on the spans of the norm-zero classes. If \(B\) is bijective, each target generator lifts by the inverse argument, proving `mapTor_surjective`. Under the additional assumption that \(A\) is surjective, `mapTor_injective` follows from injectivity on the augmentation quotients.

## The torus case

`TorusObject.IsValid.reductiveObject` equips a torus object with the chosen derived subgroup and simply connected cover. The comparison from the cocharacter lattice of the quotient torus to its fundamental group is an equivariant bijection by `torusFundamental`. In `exists_torus_representative` each norm-zero generator therefore lifts to a cocharacter with zero norm at the same level. By `ybarPlusTorNorm` its torus quotient class is torsion. Induction on the span gives a representative for every element of the reductive lattice subgroup.

`family_eq` applies `extends_torus` to that representative and the identity morphisms. Functoriality identifies the map induced by the identity on the quotient. Both families have the same value because each extends the same torus family.

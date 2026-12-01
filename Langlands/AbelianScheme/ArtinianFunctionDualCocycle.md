# Functionals on degree-one function cohomology as Čech cochain functionals

Let \(R\) be an Artinian local \(\mathbb{Q}\)-algebra with residue field \(k\),
let \(B\) be an abelian scheme over \(R\), and let \(U\) be a finite affine cover
of \(B\) with an involution \(\beta\) of its index set such that the inversion of
\(B\) maps chart \(i\) into chart \(\beta(i)\). Write \(C^p\) for the Čech
cochains of functions on \(U\) and \(d^p\colon C^p\to C^{p+1}\) for the Čech
differential.

- `functionResidueCyclesOne_surjective`: every degree-one cocycle of the
  complex reduced to \(k\) lifts to a degree-one cocycle over \(R\) modulo
  boundaries over \(k\) (`residueCycleReduction` of \(d^1\) is surjective).
- `splitFunctionDifferentialImage`: the image of \(d^1\) is a direct summand of
  \(C^2\); a linear retraction \(C^2\to\operatorname{im} d^1\) exists.
- `exists_functionCochain_dual`: every functional \(\varphi\) on the degree-one
  function cohomology \(H^1(U,\mathcal O)\) (`structureH1`) comes from a
  functional \(\varphi'\) on \(C^1\) with \(\varphi'\circ d^0=0\) and
  \(\varphi'(z)=\varphi([z])\) for every cocycle \(z\).

## Proof

For the first item, apply `residueCycleReduction_surjective_of_mod_boundaries`.
A cocycle over \(k\) has a class in the function cohomology of the special
fibre. By `structureH1ScalarEquivOnInversionCover`, this cohomology is the
scalar extension of the cohomology over \(R\). So the class is the reduction of
a class \([z]\) over \(R\) (`quotientTensor_unit_surjective`), and the cocycle
differs from the reduction of \(z\) by a boundary over \(k\). That boundary
lifts along the scalar comparison of cochains (`scalarFunctionCochainEquiv`).

The second item is `splitImage_of_residueCycleReduction_surjective`, applied
with the flatness of \(C^2\) (`functionCochain_flat`).

For the third item, \(C^2\) is flat, hence free over the Artinian ring
(`free_of_flat_artinian`). The image of \(d^1\) is a direct summand, hence
projective (`Module.Projective.of_split`). So \(d^1\) onto its image has a
section \(s\) (`Module.projective_lifting_property`). The map
\(x\mapsto x-s(d^1x)\) retracts \(C^1\) onto the cocycles and is the identity on
them. Compose it with the quotient map and \(\varphi\). Boundaries are cocycles
with zero class, so the result vanishes on the image of \(d^0\).

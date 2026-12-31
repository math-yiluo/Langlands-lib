# First cohomology and a quadratic pair of opposite Borels

Let \(Q/F\) be a quadratic Galois extension with \(F\) infinite and \(G\)
a connected reductive \(F\)-group. Fix a maximal torus \(t:T\to G\)
satisfying `IsQuadraticOppositeBorelTorus Q t`. The argument uses the
open cell for this one torus for every cocycle. It works on the cover
\(\operatorname{Spec} Q \to \operatorname{Spec} F\).

## Moving a cocycle into the cell

For a nonidentity Galois element \(\sigma\), `exists_twist_in_openCell`
applies `galoisTwistedPointDensity_of_isGalois` to the value of a
cocycle \(\xi\) at \(\sigma\). The points obtained by changing the
cochain meet the image of any open immersion into \(G_Q\) whose domain
has a \(Q\)-point. Since \(\operatorname{Spec} Q\) has just one point,
the resulting morphism factors through that open immersion. The formula
`value_twist` identifies it with the value of the twisted cocycle.

`IsQuadraticOppositeBorelTorus.exists_representative` obtains a
cocharacter with centralizer \(T_Q\) whose two opposite unipotent
subgroups \(U,V\) are interchanged by the nontrivial Galois element.
Multiplication gives the open immersion
\[
U \times T_Q \times V \longrightarrow G_Q.
\]
The triple of identities witnesses nonemptiness. The preceding argument
puts a twisted value in the cell. Projecting the lifted point onto its
three factors and reassembling it supplies the factorization required
by `exists_torusCocycle_of_torusOppositeCell`. That lemma gives a torus
cocycle with the middle coordinate as its value at \(\sigma\), whose
image is cohomologous to \(\xi\).

## Passing to continuous classes

`IsQuadraticOppositeBorelTorus.surjective_schemeH1Map` takes a
representative of a class and forms a scheme cocycle with these values
using `GaloisCocycle.ofValues`. Evaluating the torus cocycle above gives
a Galois cocycle by `value_mul`. Its values are locally constant since
the finite Galois group is discrete. Evaluating the cohomology relation
on the arrows corresponding to the Galois elements and using
`value_twist` and `value_ofValues` gives exactly the equivalence of
representatives required for equality of the continuous classes.

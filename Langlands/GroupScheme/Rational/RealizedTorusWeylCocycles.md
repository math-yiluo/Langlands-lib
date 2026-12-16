# Realized Weyl cocycles and finite families of maximal tori

Fix an extension \(K/F\) in one universe and a map \(i:T\to G\) of group
schemes over \(F\) from a commutative group scheme. Write \(W\) for the
quotient of normalizer points by centralizer points for \(i_K\). The set
`realizedTorusWeylCocycles F K i` consists of functions
\(\operatorname{Aut}_F K\to W\) of the form
\(\sigma\mapsto [g^{-1}\sigma(g)]\). A witness consists of an embedded
maximal torus \(j:S\to G\) over \(F\), a point \(g\in G(K)\), and an
isomorphism \(T_K\simeq S_K\) intertwining the two embeddings under
conjugation by \(g\). All such choices are allowed. Equality in the index
set is equality of functions. There is no need to associate a unique
function to a given torus or to realize every abstract cocycle.

For \(K/F\) algebraic and \(G\) affine and locally of finite type,
`realizedTorusWeylCocycles_subset` places this set inside the set of
crossed homomorphisms for the [quotient action](TorusWeylGaloisAction.md)
that are trivial on the fixing subgroup of some finite intermediate
field. The proof substitutes the projected function given by a witness
and uses `torusTransporterWeylCocycle_mul` and
[`torusTransporterWeylCocycle_finite_fixing`](TorusTransporterWeylCocycle.md).

## Combining finite families

`hasFiniteMaximalTorusConjugacyClasses_of_weyl_fibres` gives an internal
reduction over any field extension. Its inputs are finiteness of the
realized set, existence of a transporter from the fixed source to every
embedded maximal torus over \(F\) after extension to \(K\), and a finite
family of embedded maximal tori over \(F\) for each supplied transporter.
The last family must meet every rational conjugacy class represented by a
transporter with the same projected function, compared pointwise.

For each realized function \(c\), take a witness and apply the third input.
A second transporter whose projection is \(c\) has pointwise equal projection
to this witness by transitivity of equality. This gives a family indexed by
\(\operatorname{Fin}(n_c)\) covering the entire fibre. Choose such a family
for each \(c\). The dependent sum of their index types is finite. Reindex it
by `Fintype.equivFin`, transporting both the domains and their maps to \(G\).
For any target embedding the existence input supplies a transporter, hence
an index \(c\), and the family at \(c\) supplies an index \(a\). Applying
the inverse equivalence to the image of \((c,a)\) recovers that same pair.
The proof transports the `SubgroupConjugate` assertion along this equality.
Thus the output has precisely the [finite-family form](MaximalTorusRationalConjugacyFinitenessStatement.md),
including maximality of every entry and rational conjugacy with an
isomorphism of domains.

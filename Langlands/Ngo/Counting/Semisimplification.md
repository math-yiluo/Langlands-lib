# Splitting a finite extension of simple objects

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.2–6, the arithmetic comparison concerns semisimplifications. The following categorical construction is designed for the perverse heart over the finite field. Working in that heart retains arithmetic information. One can also apply it separately to a geometric category.

## The relation

`Semisimplification K S` is the least relation with the following properties in a preadditive category.

* A zero object or a simple object is related to itself.
* Both objects can be changed by isomorphisms.
* Given a short exact sequence and a split short complex, if the two left terms are related and the two right terms are related, then the middle terms are related.

Lean defines this relation by quantifying over all relations satisfying the three rules. The lemmas `zero`, `simple`, `iso` and `split` check that the intersection itself satisfies them. In an abelian category, the rules describe keeping the simple factors and replacing the successive extensions by direct sums. With binary biproducts and [length induction](../../Geometry/Perverse/FiniteLength.md), `exists_of_length` constructs a semisimplification by choosing a biproduct at each extension step. The construction makes no canonical choices of splittings and the module does not prove uniqueness.

## Restriction and additive invariants

An additive functor taking short exact sequences to short exact sequences and simples to simples or zero preserves the relation. It takes a splitting to a splitting, so each generating rule is preserved. For restriction with [intermediate extension](../../Geometry/Perverse/IntermediateExtension.md), the simple object criterion gives the required alternative. In the presence of a zero object every split short complex is short exact, so any isomorphism invariant additive on short exact sequences takes equal values on $K$ and $S$.

## Conditions on the constituents

In an abelian category let $P$ be a property of objects closed under isomorphisms and split extensions, and true on zero objects. If $P$ holds for every simple subquotient of $K$, then `of_simple_subquotients` proves $P(S)$. To propagate the assumption from the middle term of a short exact sequence to the left term, compose monomorphisms. For the right term, pull the subobject back along the quotient map. The map to the subobject remains epic, so its simple quotient is again a subquotient of the middle term.

In `noBoundary`, take $P$ to be the vanishing of all maps to and from objects killed by a given functor. For a split extension, insert the decomposition of the identity into the two projection and inclusion composites. The two summands vanish separately. This passes the boundary condition from the simple subquotients of the original object to its semisimplification.

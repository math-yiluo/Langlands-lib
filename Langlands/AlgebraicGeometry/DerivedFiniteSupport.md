# Derived complexes supported on disjoint closed subschemes

Laumon uses the decomposition by the finitely many supporting points on the
special fibre in the proof of Proposition (2.3.3.1). The module proves the
underlying support argument for a finite disjoint family of closed immersions.
[Laumon (1987), p. 161](https://www.numdam.org/item/PMIHES_1987__65__131_0.pdf#page=32)

`DerivedClosedSupportDecompositionStatement` takes a commutative condensed
coefficient ring, a quasi-compact scheme morphism `j : U ⟶ X`, and a finite
family of closed immersions `i a : Z a ⟶ X`. Their images are pairwise disjoint
and together cover the complement of the image of `j`. For a complex `B` with
`Lj* B` zero, the adjunction units `B ⟶ R(i a)_* L(i a)^* B` are the projections
of a limit fan. `derivedClosedSupportUnitFan` is this fan and
`isLimit_derivedClosedSupportUnitFan` gives its limit structure.

The proof assembles the units into a map to the finite biproduct of the
pushforwards. Its pullback along `j` is an isomorphism between zero objects.
For each closed immersion `i a`, every other factor vanishes after pullback.
Indeed, the pullback factors through the open complement of the image of
that factor's closed immersion, where the closed pushforward restricts to
zero. For the factor at `a`, the pulled-back unit is inverse to the counit
by the adjunction triangle identity and full faithfulness of closed
pushforward. Derived pullback preserves finite biproducts, so the pulled-back
map to the whole biproduct is an isomorphism.

To detect the original isomorphism, the proof uses the finite jointly
surjective family comprising `j` and the `i a`. Exactness of inverse image
identifies the cohomology of each derived pullback with the pullback of
cohomology. The underived pullbacks along the family jointly reflect
isomorphisms by `jointlyReflectIsomorphisms_upperStar_of_cover`. This gives
an isomorphism in every cohomological degree and hence in the derived category.
The biproduct projections compose with it to give the prescribed units.

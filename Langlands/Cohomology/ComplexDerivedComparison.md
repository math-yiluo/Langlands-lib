# Complex cohomology and right derived functors on term-acyclic objects

`Langlands.Cohomology.ComplexDerivedComparison` compares the cohomology of a
functorial cochain complex with the right derived functors of a left exact
functor, on the objects that are acyclic for every term of the complex. This
is the dimension-shifting argument behind the computation of sheaf cohomology
by an acyclic Čech cover.

## Setting

`A` and `B` are abelian categories with chosen derived categories
(`HasDerivedCategory`); `A` has enough injectives. The derived categories are
used through the right derived long exact sequence of
`Langlands.Cohomology.RightDerivedSequence` (namespace `DerivedPlus`).
`C : A ⥤ CochainComplex B ℕ` is an additive functor and `Γ : A ⥤ B` is
additive and preserves finite limits.

- `term C j` is the degree-`j` term functor `C ⋙ eval j`.
- `complexH C n` is the cohomology functor `C ⋙ homologyFunctor n`.
- `TermAcyclic C` is the property of an object `X` of `A` that
  `((term C j).rightDerived (n + 1)).obj X` is zero for all `j` and `n`.

## Main declarations

Assume in addition that every term functor `term C j` preserves finite limits,
that `zeroIso : complexH C 0 ≅ Γ.rightDerived 0`, and that
`hI` says `(complexH C (n + 1)).obj I` is zero for every injective object `I`
and every `n`.

- `comparison C Γ zeroIso hI n X` is an isomorphism
  `(complexH C n).obj X.obj ≅ (Γ.rightDerived n).obj X.obj` for `X` in the full
  subcategory of `TermAcyclic C` objects. In degree `0` it is the component of
  `zeroIso`.
- `comparisonNatIso C Γ zeroIso hI n` is the natural isomorphism
  `(TermAcyclic C).ι ⋙ complexH C n ≅ (TermAcyclic C).ι ⋙ Γ.rightDerived n`
  with these components.

## Proof

For a term-acyclic object `X`, take the short exact sequence
`X → I → Q` given by the chosen injective embedding `Injective.ι X` and its
cokernel. Its image under each term functor is short exact, because the first
derived term functors vanish at `X`, so `C` maps it to a short exact sequence
of complexes. The long exact sequence of the term functors shows that `Q` is
again term-acyclic.

In degree one, the connecting maps of the homology sequence of complexes and of
the derived functors of `Γ` are epimorphisms out of the degree-zero objects of
`Q` (their next terms vanish on the injective `I`), so both degree-one objects
are cokernels of the maps induced by `I → Q`. The private `isoOfCokernels`
compares the two cokernels through `zeroIso`. In degree `j + 2` both
connecting maps are isomorphisms, because both sides vanish on `I` in positive
degrees, and the comparison for `Q` in degree `j + 1` gives the comparison for
`X` by recursion.

For naturality, a morphism `X → Y` extends to a morphism of the chosen
injective embedding sequences by injectivity of the middle term of the
target. Naturality of both connecting maps then reduces naturality in degree
`n + 1` to naturality for the quotients in degree `n`, after cancelling the
epimorphic connecting map of the source.

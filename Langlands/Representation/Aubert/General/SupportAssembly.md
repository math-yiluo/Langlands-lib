# The sharp functor assembled by association classes

The support categories in `supportProperty` are the smooth categories
`IsInSupportCategory` indexed by subsets of simple roots. An internal
sum indexed by all subsets can involve several indices of the same
association class. `supportProperty_decomposition` assumes this sum,
invariance under association, and separation of irreducibles by the
classes. These hypotheses give a category decomposition indexed by the
quotient set.

For each class use the sum of all subrepresentations supported at a
representative. By invariance and maximality these sums contain the
corresponding terms of the original decomposition, so they span.
Closure under subquotients and separation imply disjoint irreducible
constituents across distinct classes. `invariantSubspaceCofanIsColimit`
then gives the coproduct property. The same disjointness implies
vanishing of all off-diagonal morphisms.

`StandardComplex.assembledSharp` implements the support-dependent
construction of AGIKMS v3, Appendix B, Definition B.2.2 and Theorem
B.2.3(1), pp. 157–159. It takes a category decomposition by classes and
applies `blockAssembly` to the terminal functors in the respective
degrees. It is additive and complex linear. Under `ParabolicFiniteLength`
it preserves finite length. It also preserves short exact sequences of
finite-length objects if each support category satisfies exactness
before its terminal degree. This follows from the rightmost-object
criterion in `sharpFunctor_map_isShortExact` applied to each component.

If association preserves both the support property and subset size,
`assembledSharpIso` identifies the result on a supported object with the
sharp object at the given subset. The isomorphism first projects to the
class and applies the sharp functor to the inclusion, then uses equality
of the two terminal degrees. Naturality follows from that of both steps.
This comparison transports irreducibility from the sharp object.

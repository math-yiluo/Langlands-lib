# Finite local freeness of analytic algebras

For a commutative ring sheaf `A` on `R(ℂ)` and a scalar structure map
`s : complexHolomorphicSheaf R ⟶ A`, `IsFiniteLocallyFreeAnalyticAlgebra s`
expresses finite local freeness of the associated module. Around each point
it gives an open `V` and finitely many sections over `V`. On every smaller
open their restrictions induce a bijection from tuples of scalar sections
to sections of `A` by `analyticSectionLinearCombination`. These maps are
linear and commute with restriction, so the condition describes a local
isomorphism of sheaves of modules with a finite free module.

`HasLocallyFreeBoundedFunctions.finiteLocallyFreeAnalyticAlgebra` transfers the
basis condition on ambient functions to this sheaf formulation. Surjectivity
comes from applying the given decomposition to any total representative
of a bounded section. For injectivity, the difference of two coefficient
tuples has total scalar extensions. If the two linear combinations agree,
evaluation at each covering point gives a zero combination of the
extensions. The uniqueness clause on ambient functions then gives zero
for every coefficient on the open.

*SGA 1*, Exposé XII, §1.3 gives the analytic scalar module setting. The
condition used here is the usual sheaf-of-modules criterion that a finite
local basis induces an isomorphism from a finite free module sheaf. The
bounded sections are derived from `IsBoundedCoveringFunctionOn` in
`NormalCrossingsBoundedExtension`.

The proof of Théorème 5.1, part 2(c), printed page 253, constructs a finite
normal analytic extension by local Kummer quotients and applies Corollaire
4.6. Bounded holomorphic germs pull back to the punctured regular Kummer
model, extend across the coordinate hyperplanes by removable singularities,
and descend by invariance. Conversely, properness of the finite extension
gives a uniform local bound for a holomorphic section near the whole fibre
after shrinking the base neighbourhood.

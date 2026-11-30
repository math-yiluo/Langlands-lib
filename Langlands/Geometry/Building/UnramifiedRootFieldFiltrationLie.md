# Root-field Lie lattices of root filtration groups of quasi-split groups

Lean module: `Langlands.Geometry.Building.UnramifiedRootFieldFiltrationLie` (declarations in
namespace `Langlands.BruhatTits.IntegralModels`).

`quasiSplit_exists_rootPointLieEquiv_filtration_iff hG hQS i hi v hv hH D C hD x b hhigh`: let `G`
be a quasi-split connected reductive group over a field `k` with a surjective discrete valuation
`v` whose valuation ring is Henselian, `i` a maximal split torus, `D` an `ω`-compatible apartment
class with centralizer datum `C`, `x` a point of it and `b` a relative root without higher
multiples. There are a finite separable extension `E/k`, a `k`-linear isomorphism
`Lin : E ≃ₗ[k] 𝔤_b` and a constant `c` such that, for every depth `r` and every point `g` of
`U_b(k)`, `g ∈ D.filtration x b r` exactly when `Lin⁻¹` of the intrinsic Lie vector of `g`
(`RelativeRoot.rootPointLieEquiv`) has valuation at least `r − c`
(`FieldTheory.henselianSeparableDepthLattice v hH E (r − c)`). This is the root-field
description of root filtrations of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Definition 6.1.20 and §C.1, for the Library's apartment classes.

Proof. As in the Library's `unramifiedNoHigherRootDepthKernel`: the centralizer of `i` is
represented by a closed subgroup (`fieldCentralizerRepresentability`), which is a torus because
`G` is quasi-split (`isTorus_of_quasiSplit_torusCentralizer`) and a maximal torus
(`isMaximalTorus_of_torusCentralizer_eq`); it splits over a finite Galois extension
(`torusFiniteGaloisSplitting`), where the root datum exists (`rootDatumExistence`), and the fibre
of `b` is a single Galois orbit (`rootOrbit_eq_restrictionFiber_of_torusCentralizer`). Then
`exists_rootPointLieEquiv_filtration_iff'` (module
`Langlands.Geometry.Building.RootFieldFiltrationLie`) applies with `E` the field of a root in
that orbit.

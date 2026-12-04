# Reductions of the Čech cochains of a finite open cover

`Langlands.Cohomology.SiteCech.FiniteOpenCoverReductions` identifies the Čech
cochains of a finite open cover with coefficients in a tower of torsion sheaves
with the tower of reductions of the cochains of an integral sheaf, when the
sheaf maps are reductions on every tuple intersection. It is stated for a space
`X : TopCat.{0}` and a commutative ring `R : Type`: the Library cokernel
criterion `isCokernel_of_degreewise_projection` it relies on
(`Langlands.Cohomology.InverseLimit.ReductionTowerCokernel`) requires the index
type of the complexes, here `ℕ`, to lie in the universe of the ring.

## Setting

`U : Fin k → Opens X` covers `X` (`hU`), `ℓ` is a natural number,
`L` a sheaf of `R`-modules, `T : ℕᵒᵖ ⥤ X.Sheaf (ModuleCat R)` a tower of sheaves
and `π : (Functor.const ℕᵒᵖ).obj L ⟶ T` compatible projections. The cochains
are `finiteOpenCoverCochains U hU R`
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms`), and the intersections
are indexed by the presentation `finiteOpenCoverCechPresentation U hU`.

## Main declarations

- `finiteOpenCoverCochainProjection U hU R L T π`: the induced compatible maps
  from the cochains of `L` to the tower of cochains of `T`.
- `finiteOpenCoverReductionTowerIso U hU R ℓ L T π hzero hsurj hker`: an
  isomorphism from the Library tower `reductionTower ℓ` of the cochain complex of
  `L` (the quotients by `ℓ ^ r`) to the tower of cochain complexes of `T`. The
  hypotheses say that, on the sections over every tuple intersection, the map at
  stage `r` kills `ℓ ^ r` times every section (`hzero`), is surjective (`hsurj`),
  and has kernel consisting of the multiples of `ℓ ^ r` (`hker`).

## Proof

By `finiteOpenCoverCochainTermEquiv_map`, in tuple coordinates the cochain map
at stage `r` is the product of the section maps over the intersections. Hence
it kills `ℓ ^ r` times every cochain, it is surjective (choose preimages
coordinatewise) and its kernel consists of the multiples of `ℓ ^ r` (choose
divided sections coordinatewise). The Library criterion
`isCokernel_of_degreewise_projection` then shows that each stage is the
cokernel of multiplication by `ℓ ^ r`, and `reductionTowerProjectionIso`
assembles these into an isomorphism of towers.

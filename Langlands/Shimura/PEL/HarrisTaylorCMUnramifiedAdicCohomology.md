# Adic cohomology of the smooth unramified Galois coefficient system

The inverse system of smooth unramified Galois cohomology of the Harris torsion sheaves gives a module with an action of the unramified Galois group. Its inverse limit topology makes that action jointly continuous. Extension of scalars through a place above the coefficient prime gives the corresponding λ-adic module with its linear Galois action.

## Setting

All declarations are in `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`. They take the setting of [HarrisTaylorCMUnramifiedSmoothCohomology](HarrisTaylorCMUnramifiedSmoothCohomology.md) at a small level `U` and finite place `v` of `F`. This includes the normalized CM datum, the signature charts, the moduli premises and `CMRepresentabilityStatement` supplying smooth `IsHProjective` representing schemes at each small level. The compact lift system at `U` requires finite equivariant refinements. The construction uses the theorems `coefficientActionContinuityStatement`, `groundFieldExtensionEtale` and `strongEtaleSmallIndexComparison` for coefficient-action continuity, preservation of étaleness and quasi-étaleness by ground-field extension, and the small-index étale comparison. The Harris coefficient system also uses the relative dual scheme premises and geometric coarse rigidity at `U`, the representation `ρ` over the number field `K`, and a rational finite place `p`.

Write `G = UnramifiedGaloisGroup v` with its Krull topology, `ℓ = harrisCoefficientPrime p` and `R = HarrisCoefficientIntegers K p`. The sheaf and cohomology modules have carriers in universe one over `ULift.{1, 0} R`. The group and the original coefficient ring are in universe zero. Every declaration takes a cohomological degree `degree : ℕ`. Only the extension of scalars takes a place `l : FinitePlacesAbove K p` of `K`.

## Constructions

- `cmUnramifiedHarrisCohomologyActions` uses the full inverse system `cmUnramifiedHarrisSmoothCohomology` with the coefficient reductions modulo the powers of `ℓ`. Forgetting the smoothness property and applying the representation-to-action functor gives a diagram `ℕᵒᵖ ⥤ Action (ModuleCat.{1} (ULift R)) G` with the original transitions and Galois operators.
- `cmUnramifiedHarrisAdicCohomology` is the limit in the category of actions. Its cone projections `cmUnramifiedHarrisAdicCohomologyπ` commute with the Galois action.
- `CMUnramifiedHarrisAdicSpace` is the carrier of this limit with the topology induced by all projections to stages with the discrete topology, through `ContinuousLimit.ConeSpace`. The limit is Hausdorff. The theorem `continuous_cmUnramifiedHarrisAdicAction` applies `ContinuousLimit.continuous_action` to the smoothness of every stage to give joint continuity for the limit topology.
- `cmUnramifiedHarrisLambdaCohomology` applies `ModuleCat.extendScalars (harrisLiftedCoefficientComponentMap p l)` to the limit, as a functor on actions. Its underlying module has carrier in universe one over `K_λ = FiniteCompletion K l.1`, and the operators are the scalar extensions of the operators of the limit.

The cohomology here is the smooth derived global cohomology of the Library's semilinear compact-probe model. The construction uses the topology of the discrete-stage limit. Continuity for a λ-adic vector space topology, finiteness of the λ-adic space and comparison with cohomology of the algebraic geometric fibre are further results.

## Sources and provenance

Harris, *Galois properties of cohomological automorphic forms on GL(n)* (1999), §4, p. 311, passes from finite lattice reductions to their inverse system and the corresponding lisse coefficient sheaf over the coefficient field. Milne, *Étale cohomology* (1980), Chapter V, §1, pp. 164–165, defines adic cohomology as the limit of the stage cohomology and passes to field coefficients by extension of scalars. The Lean construction takes these steps on the smooth unramified Galois cohomology of the Library's CM coefficient systems and uses the inverse limit topology on the actual limit.

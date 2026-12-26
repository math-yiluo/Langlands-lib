# Normalized families and their torus laws

Fix a field $F$ of characteristic zero with a topology, a topological group $W$,
a continuous projection $\rho:W\to\operatorname{Gal}(\overline F/F)$ and
reciprocity maps $r_E:W_E\to E^\times$ for the finite subextensions of $\overline F/F$.
The structure `NormalizedFamily ρ r` packages a single family of homomorphisms
for all tori together with the following facts.

* `abelianization` says that each $r_E$ is continuous in the module topology,
  surjective, and has kernel the closure of the commutator subgroup.
* `normalized` is `IsNormalizedTorusLLC ρ r correspondence` from `TorusLLC.Basic`.
  The projections `ordinary`, `natural` and `induced` give the ordinary
  correspondence, functoriality in any torus morphism, and evaluation on
  Weil restrictions, respectively.
* `unique` identifies every other family with the same normalization with this
  one. In particular `NormalizedFamily ρ r` is a subsingleton by proof
  irrelevance. This definition makes no existence assertion for arbitrary $W$.

## Fundamental group coordinates

For `A : NormalizedFamily ρ r`, `A.law` is `MW.TorusLaw ρ` obtained from
`A.correspondence` by `toTorusLaw`. The two evaluation formulas `law_assign`
and `law_assign_symm` use the canonical parameter and point equivalences in
`TorusLLC.FundamentalComparison` and `TorusLLC.FundamentalEquivalence`. In
particular the two descriptions recover each other on all parameters and points.
The lemmas `law_surjective`, `law_assign_eq_iff`, `law_unitary_iff` and `law_induced`
apply the corresponding transport results to `A.normalized`. They describe the
image as all continuous characters, the fibres as `MW.SameParameter`, unitarity
as boundedness of the cocycle and the value at $r_E(w)$ as evaluation at the
image of the identity cocharacter in the algebraic fundamental group.

## Inverting the convention

`NormalizedFamily.opposite` realizes $r_E^{-1}$, where inversion is pointwise.
It uses `IsWeilReciprocity.inv` and `IsNormalizedTorusLLC.inv`. Inversion on
units is continuous because it exchanges the two coordinates used to define
the topology. It preserves surjectivity and the kernel. Inverting character
values likewise preserves surjectivity and the fibres, commutes with pullback,
and preserves the norm-one condition. For the induced torus, evaluating the
inverse character at the inverse unit cancels the two inversions. These
arguments require no choice of a reciprocity normalization. Involutivity of
both inversions transports uniqueness back to the original normalization.
`opposite_correspondence` and `opposite_law_assign` give the inverse character
formulas in the two coordinate systems.

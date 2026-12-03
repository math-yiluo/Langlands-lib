# Galois smoothness of geometric CM torsion cohomology

The theorem `harrisCMGaloisCohomologySmooth` proves
`HarrisCMGaloisCohomologySmoothStatement` (module
`Langlands.Cohomology.HarrisCMCohomology.Statement`) for every choice of its
binders and at its universe parameters `wS` and `wR`, with no hypothesis beyond
those of the statement:

```lean
theorem harrisCMGaloisCohomologySmooth :
    HarrisCMGaloisCohomologySmoothStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
```

Fix a small CM level `U`, the original stable-lattice torsion coefficient
system on the geometric level `X̄_U = X_U ×_{Spec F} Spec F̄` with
`F̄ = AlgebraicClosure F`, a degree `d` and a coefficient stage `r`. The
theorem says that the constructed action of `F̄ ≃ₐ[F] F̄` on
`H^d(X̄_U, ·)` at stage `r` is smooth for the Krull topology: every
cohomology class is fixed by an open subgroup of the Galois group. The
variables of the module are those of the statement, including the two
derived-category instances at universes `wS` and `wR`.

## Proof

The proof is one application. The module
`Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel` proves
`harrisCMGaloisSmoothFiniteLevelReduction`, of type
`HarrisCMGaloisSmoothFiniteLevelReductionStatement`. That statement says
the target follows from `BaseChangeCohomologyFiniteLevelStatement`, assumed
for all fields `k`, `l` with `l / k` separable algebraic, all quasi-compact
quasi-separated `s : Y ⟶ Spec k` with `Y` in universe `0`, and all
coefficient rings `S` in universe `0`, with derived categories at the
universes `wS` and `wR`. The module
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Proof` proves that premise
for every such choice by `baseChangeCohomologyFiniteLevel`, which is
universe-polymorphic in the scheme universe and in both derived-category
universes. The proof term is

```lean
harrisCMGaloisSmoothFiniteLevelReduction D C … hRigid
  (fun s S => baseChangeCohomologyFiniteLevel s S)
```

where the implicit fields and the instance arguments of the premise are
passed by unification and instance binding.

## Mathematical content

The argument follows Harris's use of Galois smoothness for the cohomology of
his Shimura varieties (Harris 1999, proof of Proposition 4.10 and §5). It
uses the surjectivity half of SGA 4, Exposé VII, Corollaire 5.8. A class of
`H^d(X̄_U, π^* A)` comes from `H^d(X_U ×_F E, u_E^* A)` for some finite
extension `E / F` inside `F̄`; this is `BaseChangeCohomologyFiniteLevelStatement`.
The reduction then shows that such a class is fixed by every
`σ ∈ Gal(F̄ / E)`, a subgroup that is open in the Krull topology. The
pages of the two modules above give the details of each step.

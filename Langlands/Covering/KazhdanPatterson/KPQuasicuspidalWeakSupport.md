# The weak cuspidal support of a quasicuspidal representation

Kaplan, Lapid and Zou, §5.4 (printed pp. 1070–1071), define the weak cuspidal support of an
irreducible genuine representation `π` of a cover of `GL_r(F)` from a cuspidal pair
`(G_β, (ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω)` with `π ↪ i_β((ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω)`: it is `[ρ₁] + ⋯ + [ρₖ]`. For an
irreducible quasicuspidal `ρ` the pair is `(G, ρ)` itself, so the support is the single class
`[ρ]`. This module records the Lean form of that remark for the Library predicate
`IsKPWeakCuspidalSupport` (module `KPWeakCuspidalSupport`), where the datum is phrased on the
covered Levi of the one-block shape `(d)` of `GL_d(F)`.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Setting

`K s` is a central `rootsOfUnity n F`-cocycle on `GL_s(F)`; the cover of `GL_s(F)` is the
extension of `(K s).pointwiseMul (determinantTwist H c)`; `D s` gives it the topology of a
local split extension, and `ε` is a faithful character of `rootsOfUnity n F`. The one-block
shape of `GL_d(F)` is `oneBlock d hd` (`CuspidalSupport.LeviAdmissibility.oneBlock`).
Quasicuspidality of a representation of the cover (`IsKPQuasicuspidal`) is the vanishing of
its Jacquet modules along all proper standard parabolics; on the covered Levi of a block shape
`B` (`IsKPLeviQuasicuspidal`) it is the vanishing of the Jacquet modules along the proper
refinements of `B`.

## Declarations

- `isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`: for any cover `σ` of
  `GL_r(F)`, block shape `B`, block cocycles `κ`, comparison `m` and splitting data `Dᵢ`, if
  `τ` is a metaplectic tensor product `(π₁ ⊗ ⋯ ⊗ πₖ)_ω` along `B`
  (`IsGenuineMetaplecticTensorProduct`) and every `πᵢ` is quasicuspidal, then `τ` is
  quasicuspidal on the covered Levi of `B`.
- `kpOneBlockJacquet hn K H c D ε hd ρ`: the normalized Jacquet module
  (`kpNormalizedJacquet`) of a genuine representation `ρ` of the cover of `GL_d(F)` along
  `oneBlock d hd`, a genuine representation of the covered Levi of the one-block shape.
- `IsKPQuasicuspidal.oneBlockDatum`: let `ρ` be an irreducible quasicuspidal genuine
  representation of the cover of `GL_d(F)` on which the centre acts by the character `ω`, and
  let `J = kpOneBlockJacquet hn K H c D ε hd ρ`. Then `J` is a
  metaplectic tensor product of the one-term family `(ρ)` for `ω` with the comparison
  `oneBlockTrivialMapData` (trivial cochain), `J` is quasicuspidal on the covered Levi of
  `oneBlock d hd`, and `ρ` is a subrepresentation of the normalized induction of `J`.
- `IsKPQuasicuspidal.isKPWeakCuspidalSupport_singleton`: under the same hypotheses, the
  one-element multiset `{[ρ]}` (`kpWeakClassOf ρ hρ`) is a weak cuspidal support of `ρ`.

## Proofs

- `isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct`: every block shape is the shape
  `kpRootShape r I` of a root subset `I` (`kpRootShape_leviRootSubsetEquiv`); after this
  substitution, `isKPStandardCuspidal_of_isGenuineMetaplecticTensorProduct` gives standard
  cuspidality of `τ` on the covered standard Levi of `I`, and
  `isKPLeviQuasicuspidal_of_isKPStandardCuspidal_shape` converts it into quasicuspidality on
  the covered Levi of `B`.
- `IsKPQuasicuspidal.oneBlockDatum`: the tensor-product claim is
  `isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape` with the comparison
  `oneBlockTrivialMapData`; quasicuspidality of `J` is the previous theorem applied to the
  one-term family `(ρ)`; the embedding is the inverse of the isomorphism
  `oneBlockInductionJacquetIso` between the normalized induction of `J` and `ρ` (injective by
  `SmoothRep.hom_hom_injective`).
- `IsKPQuasicuspidal.isKPWeakCuspidalSupport_singleton`: the datum of `oneBlockDatum` with
  the one-block shape witnesses `IsKPWeakCuspidalSupport`; the multiset of classes of the
  one-term family is `{[ρ]}` by definition.

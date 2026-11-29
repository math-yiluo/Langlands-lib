# The conditional finite-length standard intertwining theorem: proof

Lean module: `Langlands.Representation.Plancherel.ConditionalParabolicIntertwiningProof`,
namespace `Langlands.Plancherel`.

`Langlands.Plancherel.conditionalParabolicIntertwining` proves exactly the
proposition `Langlands.Plancherel.ConditionalParabolicIntertwiningStatement.{u, uV, uW}`
of the module `Langlands.Representation.Plancherel.ParabolicIntertwiningStatement`,
at independent universes `u` (the field), `uV` (the inducing carrier) and `uW`
(the carrier of an equivalent representative).
[Statement](ParabolicIntertwiningStatement.md)

The statement is the conditional actual-point form of J.-L. Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003), 235–333, Théorème IV.1.1 (printed p.278 /
PDF p.44), with the orbit, representative square, compact picture and
rationality conventions of IV.1 (printed pp.276–278) and the norm kernel and
normalized real part of I.1 (printed pp.238–240). The statement's Markdown
gives the complete conventions.

## Scope

The theorem has no hypotheses beyond the binders of the statement itself. For
every nonarchimedean local field `F : Type u` of any characteristic, every
connected reductive group scheme `G` over `Spec F` (split, quasisplit or not,
rank zero included) with its canonical rational-point topology, every pair of
complete compatible parabolic root presentations `r`, `r'` with common Levi
composite, the supplied geometric unipotent radicals `n`, `n'`, `v`, the
representative `q` of the opposite dynamic parabolic, the actual semidirect
decompositions with closed parabolics and radicals, one compact open subgroup
`K` with both Iwasawa factorizations, continuous Levi projections and compatible
quotient Haar data, and every admissible finite-length smooth representation
`π : SmoothRep.{0, u, uV} ℂ Mpt` of the actual Levi point group, it gives:

- unimodularity of both radicals (`IsUnimodularModulus Upt hU`,
  `IsUnimodularModulus U'pt hU'`) and the squared-modulus identity
  `SquaredModulusCompatibility h hU h' hU'`;
- one real threshold `R` such that the full-root region
  `C R = parabolicPointUnramifiedIntertwiningRegion r B n q v R`, built from the
  full rational norm family `parabolicLeviRationalNormCharacters r` and the
  Weyl-induced form `B`, is nonempty and open, and its image in
  `UnramifiedTwistOrbit ν π` is open;
- on the whole saturation `Ω = unramifiedTwistOrbitSaturation ν π (C R)`, full
  source domain `domain h hU U'pt (π.twist χ) qν = ⊤` for the actual standard
  integral;
- `StandardCompactRationalOn … Ω π hfull`: one evaluation-regular denominator,
  nonzero on all of `Ω`, chosen before the source vector, with a finite
  numerator expansion for each vector;
- for every `χ ∈ Ω`, every `W : SmoothRep.{0, u, uW} ℂ Mpt` and every
  equivariant linear equivalence `e` from `π.twist χ` to `W`, full domain for
  `W` and the naturality square
  `J(W) ∘ Ind_P(e) = Ind_P'(e) ∘ J(π.twist χ)`.

No irreducibility of the induced representation and no finite-dimensionality of
`π` is assumed. The axioms of the theorem are `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The Lean term is one application:

```
conditionalParabolicIntertwiningStatement_of_statements
  rationalCoefficientModerateGrowth
  GroupScheme.relativeRootSystem
  GroupScheme.centralSplitTorusCharacter
```

Its four declaration-level dependencies are:

- `Langlands.Plancherel.conditionalParabolicIntertwiningStatement_of_statements`
  (module `Langlands.Representation.Plancherel.ParabolicCharacterDecayProof`):
  `RationalCoefficientModerateGrowthStatement.{u, uV}`,
  `RelativeRootSystemStatement.{u}` and `CentralSplitTorusCharacterStatement.{u}`
  together imply `ConditionalParabolicIntertwiningStatement.{u, uV, uW}`.
  [Reduction](ParabolicCharacterDecayProof.md)
- `Langlands.Plancherel.rationalCoefficientModerateGrowth`
  (module `Langlands.Representation.Plancherel.RationalCoefficientModerateGrowthProof`)
  proves `RationalCoefficientModerateGrowthStatement.{u, uV}`, the first
  assertion of Waldspurger's Corollary I.4.4: every matrix coefficient of an
  admissible smooth representation of `G(F)` is bounded by a constant times a
  power of the residue-normalized matrix norm of any closed matrix embedding.
  [Proof](RationalCoefficientModerateGrowthProof.md)
- `Langlands.GroupScheme.relativeRootSystem`
  (module `Langlands.GroupScheme.Rational.RelativeRootSystemProof`) proves
  `GroupScheme.RelativeRootSystemStatement.{u}`: for a maximal split torus of a
  connected reductive group over any field, the relative roots form a possibly
  nonreduced root system on their rational span, and the relative Weyl group acts
  faithfully on that span with image the Weyl group of this root system.
- `Langlands.GroupScheme.centralSplitTorusCharacter`
  (module `Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof`)
  proves `GroupScheme.CentralSplitTorusCharacterStatement.{u}`: over every field,
  every nonzero rational character of a connected reductive group restricts to a
  nonzero character of some central split torus.

The universe parameters pass through unchanged: the two structural theorems are
used at the field universe `u`, moderate growth at `u` and `uV`, and the
reduction keeps `uW` independent.

## How the reduction uses these theorems

`conditionalParabolicIntertwiningStatement_of_statements` is the composite of
the following Library results, all over the same binders as the statement.

1. `rationalFiniteLengthModerateGrowth_of_coefficientGrowth` (module
   `Langlands.Representation.Plancherel.RationalModerateGrowthUniformization`)
   turns coefficientwise moderate growth into
   `RationalFiniteLengthModerateGrowthStatement`, the finite-length assertion of
   Waldspurger I.4.4: one exponent for every vector and smooth functional.
2. `parabolicSquaredModulusInput_of_statements` derives
   `ParabolicSquaredModulusInput`, the identity
   `δ_U(m) δ_U'(m) = δ_(U∩U')(m)^2` on the common Levi points, from the relative
   root system and central split tori, by
   `parabolic_squaredModulusCompatibility_of_structural`.
3. `parabolicCharacterDecayInput_of_statements` derives
   `ParabolicCharacterDecayInput`, the decay of the weights `δ_P^{1/2} χ` along
   the opposite chart faster than any power of the height on the regions `C R`,
   from the same two structural theorems (see the
   [reduction module](ParabolicCharacterDecayProof.md) for the estimate).
4. `conditionalParabolicIntertwiningStatement_of_characterDecay` (module
   `Langlands.Representation.Plancherel.ParabolicIntertwiningDecayAssembly`)
   receives these three inputs. Its first step,
   `conditionalParabolicIntertwiningInputs_of_characterDecay` in the same
   module, combines them into `ConditionalParabolicIntertwiningInputs`:
   squared-modulus compatibility, one threshold `R` with full convergence on
   `C R`, and local domination of the compact integrands on `C R`.
5. Its second step, `conditionalParabolicIntertwiningStatement_of_inputs` (module
   `Langlands.Representation.Plancherel.ParabolicIntertwiningReduction`) then
   supplies the remaining conclusions: radical unimodularity by
   `parabolicRadical_isUnimodular` (module
   `Langlands.Representation.Plancherel.ParabolicRadicalUnimodularity`),
   nonemptiness and openness of `C R` by
   `parabolicPointUnramifiedIntertwiningRegion_nonempty` and
   `isOpen_parabolicPointUnramifiedIntertwiningRegion`, domination on the
   saturation by `compactIntegralLocallyDominatedOn_saturation` (module
   `Langlands.Representation.Plancherel.CompactIntegralSaturation`), and openness of
   the orbit image, full domain on the saturation, `StandardCompactRationalOn`
   and the representative square by
   `parabolicLevi_intertwiningConclusion_of_dominated` (module
   `Langlands.Representation.Plancherel.ParabolicIntertwiningAssembly`).

## Provenance

The statement formalizes Waldspurger's Théorème IV.1.1 in the conditional form
described in its Markdown. This proof is an internal composition of the four
Library theorems named above; the route of the reduction is described in the
Markdown of the modules it passes through and is not transcribed from the source.

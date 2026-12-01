# Renard VI.9.6, Proposition: proof of the opposite-Jacquet pairing

Module `Langlands.Representation.Exponents.LeviJacquetOppositePairingProof`, namespace
`Langlands.Aubert.General.RepresentedParabolic`.

The module contains one theorem,

```text
leviJacquetOppositePairing : LeviJacquetOppositePairingStatement.{u, v}
```

for arbitrary independent universe levels `u` (field) and `v` (representation carrier).
Its type is exactly the Library proposition `LeviJacquetOppositePairingStatement` of module
`Langlands.Representation.Exponents.LeviJacquetOppositePairingStatement`, which formulates
the Proposition of Renard 2026, VI.9.6 (printed p.202 / PDF p.208), for represented
parabolics. The statement, its notation and its comparison with the source are explained
in `LeviJacquetOppositePairingStatement.md`. Inspecting the theorem reports only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## What is proved

Let `k` be a nonarchimedean local field in `Type u` and `G` a connected reductive group
scheme over `k`, with `G(F)` carrying its canonical topology and the stated local
compactness and nonarchimedean-group instances. Let `P = MN` and `P̄ = M N̄` be two actual
rational parabolic triples with `mbar ≫ pbar = m ≫ p` and
`P(F) ∩ P̄(F) = M(F)`. For every smooth complex representation `(π, V)` of `G(F)` with
carrier in `Type v`, the theorem gives an isomorphism

`E : r_{P̄}^G(π̃) ≅ (r_P^G π)~`

of smooth representations of `M(F)`, chosen before any split component or presentation.
With `⟨x, y⟩_P = E(y)(x)`, for every commutative group scheme `A`, every `a : A → M` and
every `ParabolicRootPresentation p m a`, with `Δ` the restricted simple roots outside `J`:

- (VI.9.6.4) for all `v ∈ V`, `λ ∈ Ṽ` and `t ∈ CAstrict k A Δ`, for all sufficiently
  large `j`,
  `⟨r_P^G(π)(t^j) j_N(v), j_{N̄}(λ)⟩_P = δ_P^{1/2}(t^j) λ(π(t^j) v)`;
- (VI.9.6.5) for all `v ∈ V` and `λ ∈ Ṽ` there is a real `ε > 0` such that for all
  `t ∈ CAepsilon k A Δ ε`,
  `⟨r_P^G(π)(t) j_N(v), j_{N̄}(λ)⟩_P = δ_P^{1/2}(t) λ(π(t) v)`.

No hypothesis is added to the statement: `π` is an arbitrary smooth representation (no
admissibility or finiteness), every split component and compatible presentation is
tested, none is asserted to exist, and the quantifier order of both clauses is that of
the statement.

## The implemented proof

The proof is one application of the Library theorem
`leviJacquetOppositePairing_of_structure` (module
`Langlands.Representation.Exponents.LeviJacquetOppositePairingStructure`). That theorem
proves `LeviJacquetOppositePairingStructureStatement.{u, v}`: five structural
propositions together imply `LeviJacquetOppositePairingStatement.{u, v}`. The proof
supplies each of the five by a proved Library theorem:

| Premise | Library theorem | Module | Source |
| --- | --- | --- | --- |
| `GroupScheme.ParabolicDynamicStatement.{u}` | `GroupScheme.parabolicDynamic` | `Langlands.GroupScheme.Absolute.ParabolicDynamicProof` | parabolic subgroups are dynamic, Milne, Theorem 25.1 |
| `RationalPointFamily.UniformCompressionStabilizationStatement.{u, v}` | `RationalPointFamily.uniformCompressionStabilization` | `Langlands.Representation.Exponents.UniformCompressionStabilization` | Renard VI.9.1, Proposition |
| `GroupScheme.RelativeRootReflectionExistenceStatement.{u}` | `GroupScheme.relativeRootReflectionExistence` | `Langlands.GroupScheme.Rational.RootReflectionExistenceProof` | reflections of relative roots |
| `GroupScheme.CentralSplitTorusCharacterStatement.{u}` | `GroupScheme.centralSplitTorusCharacter` | `Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof` | characters on a central split torus |
| `PresentationConeContractionStatement.{u}` | `presentationConeContraction` | `Langlands.Representation.Exponents.PresentationConeContractionProof` | Renard V.5.2 (iii) |

The stabilization theorem is used at the same universes `{u, v}` as the target, as the
reduction requires; the other four premises involve only the field universe `u`.

## The route through the reduction

The mathematics is carried by `leviJacquetOppositePairing_of_structure`, explained in
`LeviJacquetOppositePairingStructure.md`. In summary, for fixed `P`, `P̄` and `π`:

1. Parabolic dynamics gives a cocharacter `χ` with `P = P(χ)` and `M = M(χ)`. The radical
   image `N(F)` is then the dynamic radical `N(χ)(F)`, and the proved opposite-parabolic
   uniqueness `GroupScheme.oppositeDynamicParabolicUniqueness`, with the same-Levi and
   intersection hypotheses, identifies `N̄(F)` with `N(χ⁻¹)(F)`.
2. Relative root reflections and characters of central split tori give the reciprocity
   `δ_{N̄}(m) δ_N(m) = 1` of the Haar scaling characters on `M(F)`, hence of the inverse
   half characters that normalize the two Jacquet functors.
3. From uniform stabilization and this reciprocity,
   `RationalPointFamily.exists_isStableLiftDuality_of_dynamic` produces an `M(F)`-central
   element with an opposite Iwahori contraction basis, and a natural isomorphism
   `Ψ : r_{N̄}(π̃) ≅ (r_N π)~` with the stable-lift duality property: a Jacquet class has,
   at every small basis subgroup `K`, a `K`-fixed lift `v` such that `Ψ` pairs the class
   of every `K`-fixed `λ` with it by `λ(v)`.
4. Pulling `Ψ` back along the two Levi-point identifications `leviPointsEquiv pbar mbar`
   and `leviPointsEquiv p m` of the common Levi image gives the isomorphism `E` between
   the represented Jacquet functors of the statement, before any split component or
   presentation is chosen.
5. For (VI.9.6.5): given `A`, `a`, a presentation, `v` and `λ`, the stable-lift pairing
   agrees with evaluation after translating `v` by an `M(F)`-central element that
   conjugates a suitable compact subset `C` of `N(F)` into the stabilizer of `λ`. The
   cone contraction theorem gives `ε > 0` such that every point of `C_A^+(ε)` does this;
   points of a split component are central in `M(F)`. The factor `δ_P^{1/2}(t)` comes
   from the normalized Jacquet action, `r_P^G(π)(t) j_N(v) = δ_P^{1/2}(t) j_N(π(t) v)`.
6. For (VI.9.6.4): `Δ` is finite, so for `t ∈ C_A^{++}` all sufficiently large powers
   `t^j` lie in `C_A^+(ε)` for the `ε` of step 5.

## Provenance

The theorem composes proved Library theorems and adds no new mathematical claim. The
source is David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`: VI.9.6,
Proposition and its proof (printed pp.202–205 / PDF pp.208–211), VI.9.1 (printed
pp.195–198 / PDF pp.201–204) and V.5.2 (iii) (printed p.123 / PDF p.129). The source
builds the pairing level by level from the decompositions `V^K = V^K_0 ⊕ V^K_*` and the
sections `s^K_P`, and derives (VI.9.6.5) from Remark 3 of VI.9.1. The Library route
replaces this with the stable-lift duality of the dynamic parabolic and the cone
contraction of V.5.2 (iii), as described above.

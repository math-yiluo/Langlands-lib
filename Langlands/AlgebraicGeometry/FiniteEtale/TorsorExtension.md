# Extending finite geometric torsors over a dense open subscheme of a normal scheme

The module works with the Library's predicate `IsFiniteGeometricTorsor X P`
for an action `P` of a group `G` on an object of the small étale site of `X`:
`G` is finite, the structure map is finite and surjective, and any two
separably-closed-field points of the total space with the same image in `X`
differ by a unique deck transformation.

## Main results

* `isFiniteGeometricTorsor_of_fiber` (**torsor criterion**). Let `S` be
  connected and locally Noetherian, `s` a geometric point of `S`, and `Q` an
  action of a finite group `G` on a finite étale cover of `S` with nonempty
  total space. If `G` acts freely and transitively on the geometric fibre of
  `Q` at `s`, then `Q`, viewed in the small étale site by `coverToEtale`, is a
  finite geometric torsor.
* `torsorCover_smul_eq_of_smul_eq`: an element of `π₁(X, t)` that fixes one
  point of the geometric fibre at `t` of the cover underlying a finite
  geometric torsor fixes the whole fibre.
  `torsorCover_pullback_smul_eq_of_smul_eq` is the same statement for the
  pullback of a torsor along `b : X' ⟶ X`, with the hypothesis on the image of
  `τ ∈ π₁(X', t')` in `π₁(X, t' ≫ b)`.
* `exists_isFiniteGeometricTorsor_extension` (**extension of torsors**). Let
  `b : X ⟶ S` be an open immersion into an irreducible locally Noetherian
  scheme whose stalks are integrally closed domains, and `t` a geometric point
  of `X`. If the kernel of `π₁(X, t) → π₁(S, t ≫ b)` acts trivially on the
  geometric fibre at `t` of a finite geometric `G`-torsor `P` on `X`, there is
  a finite geometric `G`-torsor `T` on `S` whose pullback along `b`
  (`etaleTorsorPullbackFunctor b G`) is isomorphic to `P` as a `G`-object.

## Proofs

`existsUnique_sigmaFactor` shows that a morphism from a nonempty one-point
scheme into a scheme coproduct `∐ Xᵢ` factors through exactly one summand,
using the Library's description of the points of a coproduct.

For an action `Q` of `G` on a cover `Y ⟶ S`, `kernelComparison Q` is the
morphism `∐_{g ∈ G} Y ⟶ Y ×_S Y` that is the graph `y ↦ (y, g • y)` on the
summand of `g`. When it is an isomorphism, `existsUnique_deck_of_isIso` gives
the torsor condition at every field-valued point: the pair of points lifts
through its inverse, the lift lies in a unique summand, and that summand is
the required deck transformation. For finite `G`, both sides are finite étale
covers of `S` (the source by the Library's finite-coproduct results on proper
and étale morphisms and the fact that proper locally quasi-finite morphisms
are finite). `isIso_kernelComparison_of_fiber` checks that the comparison
induces a bijection of geometric fibres at `s`: injectivity and surjectivity
are the freeness and transitivity hypotheses. The fibre functor of the
Library's Galois category of covers of a connected base reflects
isomorphisms, so the comparison is an isomorphism of covers. The structure
map is surjective because its image is nonempty, open by étaleness, and
closed by finiteness in the connected base. Together these give the torsor
criterion.

`torsorCover_smul_eq_of_smul_eq` writes any point of the fibre as the image of
the fixed point under a deck transformation and uses that the monodromy action
commutes with morphisms of covers (`smul_naturality`). The pullback version
transports the fixed point through `pullbackFiberEquiv` and its compatibility
`pullbackFiberEquiv_smul` with `fundamentalGroupMap`, and applies the first
statement to the pullback torsor (`IsFiniteGeometricTorsor.pullback`).

For the extension, `exists_pullback_iso_of_ker_smul_eq` of the module
`OpenImmersionExtension` gives a cover `𝒴` of `S` with an isomorphism `e`
from its pullback to the cover `torsorCover P hP` underlying `P`. Pullback
along `b` is full and faithful by the same module, so each deck transformation
of `P`, conjugated by `e`, is the pullback of a unique endomorphism of `𝒴`;
`torsorExtensionAction` is the resulting action of `G` on `𝒴`. Through the
fibre bijection of the pullback and `e`, the geometric fibre of `𝒴` at `t ≫ b`
is `G`-equivariantly identified with the nonempty fibre of `P` at `t`, where
`G` acts freely and transitively. This gives nonemptiness of `𝒴` and allows
the torsor criterion on the connected base `S`. The isomorphism of `G`-objects
between the pullback of the extended torsor and `P` is `e`, compatible with
the actions by construction
(`etaleTorsorPullbackFunctor_mapAction_ρ_left` identifies the pulled-back
action with the pullbacks of the deck transformations).

## Origin

For a surjective finite étale cover `Y ⟶ S` with an action of a finite
constant group `G`, the torsor criterion is invertibility of the comparison
`G × Y ⟶ Y ×_S Y`. Over a connected locally Noetherian base, nonemptiness of
`Y` gives surjectivity, and the Galois category of finite étale covers lets
the proof check invertibility on one geometric fibre (SGA 1, Exposé V, §7,
printed p. 115 of the recomposed edition `sga1-arxiv-math-0206203v2`). The
extension combines this criterion with `OpenImmersionExtension`, which uses
the connected-cover argument of the generic-point result in SGA 1, Exposé V,
Proposition 8.2 (printed pp. 117–118) for a nonempty open subscheme.

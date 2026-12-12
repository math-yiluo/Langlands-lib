# Labesse's matching of elementary functions for unramified unitary similitudes

The module `Langlands.BaseChange.Unitary.SimilitudeRegularElementaryMatchingProof` proves the
proposition `Langlands.BaseChange.Unitary.UnramifiedSimilitudeRegularElementaryMatching` of the
module `Langlands.BaseChange.Unitary.SimilitudeElementaryFunctions`:

```text
theorem unramifiedSimilitudeRegularElementaryMatching
    (D : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeRegularElementaryMatching.{u, v, z, w, a, b, r, c, d, e} D
```

for every characteristic-zero non-archimedean local field `F : Type r`, every `n` with
`[NeZero n]`, every unramified similitude datum `D` and all universe parameters
`u v z w a b r c d e`. No hypothesis is added: the theorem holds for split and nonsplit
coefficient algebras and for elementary parameters that are not regular.

## Mathematical content

This is Labesse's Proposition 3 (Labesse, *Fonctions élémentaires et lemme fondamental pour le
changement de base stable*, Duke Math. J. 61 (1990), with Lemmas 1 and 2, printed
pp. 521–522): for a positive parameter `t = ϖ^τ`, `u = ϖ^υ` of exact cyclic norm and
compatible compact open levels `K_F`, `K_L` with the same intersections with the Levi
subgroups, the ordinary elementary function of `K_F t K_F` and the twisted elementary function
of `K_L u K_L` have matching stable orbital integrals on every regular semisimple stable
class. Lemmas 1 and 2 show that a (twisted) conjugation between two elements of `(K ∩ M) t`,
resp. `(K ∩ M) u`, lies in the Levi subgroup `M`, so the orbital integrals of the elementary
functions reduce to unit orbital integrals in the Levi, which Kottwitz's fixed-point
correspondence matches (Kottwitz, *Base change for unit elements of Hecke algebras*,
Compositio Math. 60 (1986), §1, printed pp. 240–241).

## Proof

The theorem is the application of
`unramifiedSimilitudeRegularElementaryMatchingReduction`
(module `Langlands.BaseChange.Unitary.SimilitudeElementaryMatchingReduction`), which proves
that the three test-function-independent facts below imply the matching, to the Library's
proofs of those facts:

- `unramifiedSimilitudeRegularClassDescription D : UnramifiedSimilitudeRegularClassDescription D`
  (module `Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription`): the description of
  the ordinary classes in a regular semisimple stable class and of the twisted classes in its
  norm fibre, with finitely many classes of each kind;
- `unramifiedSimilitudeHaarUnimodular D : UnramifiedSimilitudeHaarUnimodular D`
  (module `Langlands.BaseChange.Unitary.SimilitudeHaarUnimodularProof`): the normalized Haar
  measures of the similitude groups over `F` and over the cyclic unramified étale algebra are
  right invariant;
- `unramifiedSimilitudeRegularOrbitalIntegrability D :
  UnramifiedSimilitudeRegularOrbitalIntegrability D`
  (module `Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalIntegrabilityProof`): regular
  ordinary and twisted orbit functions of Schwartz–Bruhat functions are integrable for every
  compatible quotient measure.

The module adds no other declaration. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

# Positivity of orbital integrals near the point

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalPositivity`
states `OrbitalPositivityStatement`. It says that an orbital integral whose
character is trivial on the full centralizer is detected by nonnegative
tests supported near its point.

## Setting

- `G` is a topological group that is locally compact and second countable,
  with its Borel σ-algebra.
- `B : TwistedSpace G X` is a twisted space over a locally compact Hausdorff
  space `X`, with twisted conjugation `B.conj x q = x⁻¹ q x`.
- `p : X` is a point and `H ≤ B.centralizer p` a subgroup of its full
  centralizer.
- `m : OrbitMeasure dg H` is an orbit measure: a Haar measure on `H` and a
  quotient measure `m.ν` on `H\G` compatible with `dg`.
- `ω : G →* ℂˣ` is a character.

The orbital integral is the Library's `SimultaneousTransfer.orbital`:
`orbital B p h m ω f = ∫_{H\G} weightedOrbit B p h ω f dν`, whose integrand
is `Hx ↦ ω(x) f(x⁻¹ p x)` when `ω` is trivial on `H`.

## Statement

`OrbitalPositivityStatement B p h m ω` assumes:

1. `B.IsTopological`: the two actions are jointly continuous and open;
2. `ω` is continuous as a map to `ℂ`;
3. the conjugacy class `{q | B.IsConjugate ⊤ p q}` of `p` is locally closed
   in `X`;
4. `ω` is trivial on the full centralizer `B.centralizer p`.

It concludes that some neighbourhood `W` of `p` has the following property.
Let `f : X → ℂ` be continuous with real nonnegative values, support in `W`,
and `f p ≠ 0`, such that the integrand `weightedOrbit B p h ω f` is
integrable for `m.ν`. Then `orbital B p h m ω f` has positive real part, so
it is nonzero.

## Mathematical origin

This is the standard argument that orbital integrals detect their point. By
the open mapping theorem for the transitive action of `G` on the class of
`p`, which is a Baire space since it is locally closed in a locally compact
Hausdorff space, `x⁻¹ p x` near `p` forces `x` into `Z · S` for any given
neighbourhood `S` of `1`, where `Z` is the centralizer of `p`. Take `S`
where `Re ω > 0`. Since `ω` is trivial on `Z`, the integrand has
nonnegative real part, and it is positive near the coset of `1`. A nonzero
regular right invariant measure on `H\G` charges every nonempty open set.

The hypotheses 3 and 4 are needed. Without local closedness the class can
accumulate on itself, as for an irrational line in a torus, and `x⁻¹ p x`
near `p` no longer forces `ω(x)` near `1`. When `ω` is nontrivial on the
centralizer, orbital integrals vanish (MW II.1.2 and its Remarque, Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
printed pp. 185–186).

# Vanishing of orbital integrals by cancellation over the components

The module `Langlands.Stabilization.Local.WeightedReal.OrbitalCancellation`
states `OrbitalCancellationStatement`. An orbital integral over `H\G`, where
`H` is a normal subgroup of finite index in the full centralizer, vanishes
when the character `ω` is nontrivial on the full centralizer.

## Setting

- `G` is a topological group that is locally compact and second countable,
  with its Borel σ-algebra and a Haar measure `dg`.
- `B : TwistedSpace G X` is a twisted space, with twisted conjugation
  `B.conj x q = x⁻¹ q x`; no topology on `X` is needed.
- `p : X`, `H ≤ B.centralizer p`, and `m : OrbitMeasure dg H` is an orbit
  measure: a Haar measure `m.dh` on `H` that is also right invariant, and a
  quotient measure `m.ν` on `H\G` compatible with `dg` and `m.dh`.
- `ω : G →* ℂˣ` is a character. The orbital integral is the Library's
  `SimultaneousTransfer.orbital B p h m ω f`, the integral over `H\G` of
  `Hx ↦ ω(x) f(x⁻¹ p x)`. Its integrand `weightedOrbit` is zero when `ω` is
  nontrivial on `H`.

## Statement

`OrbitalCancellationStatement B p h m ω` assumes:

1. `H`, viewed in the full centralizer `B.centralizer p` (as
   `H.subgroupOf (B.centralizer p)`), is a normal subgroup;
2. it has finite index there;
3. `ω` is nontrivial on the full centralizer `B.centralizer p`.

It concludes that `orbital B p h m ω f = 0` for every function
`f : X → ℂ`.

No integrability is assumed: the orbital integral is a Bochner integral,
which is zero for a non-integrable integrand.

With `N p = H` for each point, this gives hypothesis 5 of
`OrbitalPairingStatement` (module
`Langlands.Stabilization.Local.WeightedReal.OrbitalPairing`) at the data
whose orbit measure is `m`.

## Mathematical origin

In MW II.1.2 (vol. 1, printed pp. 185–186) the weighted orbital integrals
are integrals over `M_γ(F)\G(F)`, with a Haar measure on the group
`M_γ(F)` of rational points of the neutral component of the centralizer.
They are set to zero when `ω` is nontrivial on `M_γ(F)`, and the Remarque
states that they vanish when `ω` is nontrivial on the full centralizer
`Z_M(γ; F)`. For `M̃ = G̃` the weight is `1` and this is the vanishing of the
twisted orbital integral. The group `M_γ(F)` is a normal subgroup of finite
index of `Z_M(γ; F)`.

The verification is a cancellation over the components: for `z` in the
centralizer, the substitution `x ↦ z x` multiplies the integral by `ω(z)`,
because conjugation by `z` preserves the Haar measure of the normal
subgroup. The statement isolates this argument for a general group with a
normal subgroup of finite index in the centralizer.

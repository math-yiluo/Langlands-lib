# Statements: basic isocrystals and rigid inner twists

Source: T. Kaletha, *Rigid inner forms vs isocrystals*, J. Eur. Math. Soc. 20 (2018), cited from
arXiv 1502.00650v2 (source id `kaletha-rigid-vs-isocrystals-1502-00650-v2`, SHA-256
`067aa7999a96980da07ebf90ab5cf7b30819a34235460c0818ad6d96dae2cfb3`), §3.1 and §3.3. Definitions
are in `Langlands.Endoscopy.Rigid.Isocrystal`. Both statements are for a `p`-adic field `F`
(a nonarchimedean local field of characteristic `0`), with the Library's local invariant
`GaloisCohomology.Local.invariant`. This file states the results and does not prove them.

- `DistinguishedExtensionExistenceStatement`: there is an extension of `Γ` by `𝔻` with Kottwitz's
  distinguished class (display (3.1); the source constructs the class from
  `H²(Γ, 𝕞) = lim H²(Γ, μ_n) = ℤ̂`).
- `PushoutRealizationStatement`: for Kaletha's canonical extension `W` of `Γ` by `u` and a
  distinguished `𝓔`, there is a homomorphism of extensions `W → 𝓔` restricting to `φ : u → 𝔻` on
  `u` (diagram (3.13)). The source obtains it from Kaletha 2016, Proposition 3.2 (`φ_n` sends
  `-1 ∈ H²(Γ, u)` to `1 ∈ H²(Γ, μ_n)`) and Lemma 3.1: the push-out of `W` along `φ` has the
  distinguished class, and extensions with the same class are isomorphic.

With such a map, `comparisonMap` is Kaletha's map (3.14) `B(G)_bas → H¹(u → W, Z(G) → G)`.

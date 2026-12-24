# A maximal torus of a twisted form, on `K`-points of `G`, proof

The module `Langlands.Endoscopy.LocalDuality.TwistedFormStableTorus` proves

`Langlands.Endoscopy.LocalDuality.twistedFormStableTorus :
TwistedFormStableTorusStatement`.

## Helper lemmas

In the namespace `Langlands.Endoscopy.LocalDuality.TwistedFormStableTorus`:

* `affinePointsTarget_smul`: for a homomorphism of group schemes `q : G ⟶ Q`
  over `F`, the induced map on `K`-points commutes with the Galois action,
  `q(σ • g) = σ • q(g)`; both sides unfold to the same composite of morphisms
  of schemes.
* `rationalPoints_map_injective`: a closed subgroup `f : H ⟶ G`
  (`IsClosedSubgroup f`, a closed immersion on underlying schemes) is
  injective on rational points, because a closed immersion is a monomorphism.

## Proof of `twistedFormStableTorus`

Let `F`, `K`, `G`, `H`, `e`, `c` be as in the statement, with the transport
identity `Φ(σ • h) = c(σ) σ(Φ(h)) c(σ)⁻¹` for the map `Φ` of `e` on
`K`-points.

1. `H` is smooth over `F` by Cartier's theorem (`affineCartierSmooth`, using
   `CharZero F`), so `maximalTorusExistence` gives a maximal torus
   `i : T_H → H` over `F`.
2. Its base change `iK : S → H_K` along `F → K` is a maximal torus of `H_K`
   (`maximalTorusBaseChange`), and `j = iK ≫ e.hom` is a maximal torus of
   `G_K` (`IsMaximalTorus.comp_iso`).
3. Let `ψ : T_H(K) → G(K)` be `Φ` composed with the map of `i` on `K`-points.
   The `K`-points of `j`, read in `G(K)` through `baseChangeCoeffEquiv`, are
   `ψ` of the `K`-points of `T_H` (rewriting with `baseChangeCoeffEquiv_map`);
   `ψ` is injective because `j` is a closed subgroup
   (`rationalPoints_map_injective`); and
   `ψ(σ • y) = c(σ) σ(ψ(y)) c(σ)⁻¹` by `affinePointsTarget_smul` and the
   transport identity.
4. Take `T = ψ.range`. Clause 1 of the conclusion is step 3; clause 2 is the
   last identity of step 3.
5. For clause 3, `torusGaloisHilbert90` (the proof of
   `Langlands.GroupScheme.TorusGaloisHilbert90Statement`) applied to the
   torus `T_H` gives `Δ₀`. A locally constant `T`-valued `a` that is a
   `⋆`-cocycle on `Δ ≤ Δ₀` lifts through the injective `ψ` to `a'` with
   values in `T_H(K)`; `a'` is locally constant (it is `a` followed by a
   choice of preimages) and a cocycle for the Galois action on `Δ`
   (injectivity of `ψ` and the identity of step 3). Hilbert 90 gives
   `t ∈ T_H(K)` with `a'(δ) = t⁻¹ δ(t)` on `Δ`, and `ψ(t) ∈ T` is the
   required element.

This follows J.-P. Serre, *Galois cohomology*, Springer 1997, III §4.3
(proof of Lemma 6, which cites Rosenlicht and A. Borel, *Linear algebraic
groups*, Theorem 18.2, for the maximal torus; step (ii) of the proof of
Theorem 4 for Hilbert 90).

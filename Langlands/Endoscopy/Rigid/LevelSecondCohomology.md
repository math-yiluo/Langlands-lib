# `H²(Γ, u_{E/F,n})` by the pairing with invariant characters

This file proves `LevelSecondCohomologyStatement` (`Langlands.Endoscopy.Rigid.GerbeStatement`) as
`levelSecondCohomology`. This is the levelwise computation of `H²(Γ, u_{E/F,n})` in Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1, proof of
Theorem 3.1. For a local field `F` with separable closure `K`, a local invariant
`inv : H²(Γ, Kˣ) → ℚ/ℤ` (`IsLocalInvariant`) and a level `i = (N, n)` with `E = K^N` and
`d = gcd(n, [E : F])`:

- a locally constant `2`-cocycle `c` with values in `u_{E/F,n}(K)` is a coboundary exactly when
  `inv` of the push-forward of `c` along every character `a · N_{E/F}` (`levelCharacter`)
  vanishes;
- every `q ∈ ℚ/ℤ` with `d q = 0` is `inv` of the push-forward of some locally constant
  `2`-cocycle along the generator `(n/d) · N_{E/F}`.

## Proof

The proof is a case analysis on the local invariant (`IsLocalInvariant`):

- `nonarchimedean`: `F` is a nonarchimedean local field of characteristic `0` and `inv` is the
  invariant map `invariant F K`. The two conjuncts are `isTwoCoboundary_iff_levelCharacter` and
  `exists_hasInvariant_levelCharacter` (`Langlands.Endoscopy.Rigid.LevelNonarchimedean`), with
  the valuative relation, topology and local-field structure of the constructor installed as
  instances.
- `archimedean`: `F` is isomorphic to `ℝ` or `ℂ` and `inv` sends the nonzero classes to `1/2`.
  Both conjuncts are `levelSecondCohomology_archimedean`
  (`Langlands.Endoscopy.Rigid.LevelArchimedean`).

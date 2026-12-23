# The canonical extension from the levelwise computation of `H²(Γ, u_{E/F,n})`

This file constructs an extension of `Γ` by `u` with Kaletha's canonical class (T. Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of Theorem 3.1
and §3.2, printed pp. 571–572; source id `kaletha-rigid-inner-forms-2016`). It assumes the
levelwise computation `LevelSecondCohomologyStatement` of
`Langlands.Endoscopy.Rigid.GerbeStatement` and the additivity of the invariant map `inv`, and
it works along a cofinal tower of levels (`LevelTower`). The file assumes these results as
hypotheses and does not prove them.

Kaletha shows that `H²(Γ, u) = lim H²(Γ, u_{E/F,n})` and that the levelwise classes of pairing
`-1` form a compatible system, the canonical class `ξ`. He then takes the extension with class
`ξ` (Neukirch–Schmidt–Wingberg Theorem 2.7.7). Here the compatible system is built at the
level of cocycles, along the tower, and glued (`Langlands.Endoscopy.Rigid.CanonicalExtension.Limit`).
The extension is the crossed product of the glued cocycle
(`Langlands.Endoscopy.Rigid.CanonicalExtension.CrossedProduct`).

## Contents

- `rationalClass_natCast`: integers have class `0` in `ℚ/ℤ`.
- `IsCanonicalLevelCocycle inv i c`: `c` is a locally constant `2`-cocycle with values in
  `u_{E/F,n}`. For every invariant character `a · N_{E/F}` (`n ∣ a [E : F]`), the
  `Kˣ`-valued cocycle `(a · N_{E/F}) ∘ c` has invariant `-a/n`. These are the cocycles
  representing the image of the canonical class at the level `i = (E/F, n)`. The definition
  is internal to this construction: it is the levelwise form of the condition in
  `UExtension.IsCanonical`.
- `IsCanonicalLevelCocycle.transition`: for `i ≤ j`, the image of a canonical level cocycle at
  `j` under the transition map is canonical at `i`. Equivariance of `transitionU` preserves the
  cocycle property. The character `a · N_{E/F}` pulls back to `a (m/n) · N_{E'/F}`
  (`levelCharacter_transitionU_mul`), whose invariant `-a (m/n)/m` equals `-a/n`
  (`cast_mul_div_order`).
- `exists_isCanonicalLevelCocycle`: every level carries a canonical level cocycle. With
  `d = gcd(n, [E : F])`, the second half of `LevelSecondCohomologyStatement` gives a cocycle
  `c` whose pairing with the generator `(n/d) · N_{E/F}` has invariant `-1/d`, since
  `d · (-1/d) = 0`. If `n ∣ a [E : F]`, then `n/d` divides `a ([E : F]/d)` and is coprime
  to `[E : F]/d`, so `a = (n/d) b`. Then `a · N_{E/F}` is the `b`-th power of the generator
  (`levelCharacter_mul`), and its invariant is `b · (-1/d) = -a/n` (`HasInvariant.pow`).
- `exists_isCanonicalLevelCocycle_lift`: for `i ≤ j`, a canonical level cocycle `c` at `i`
  is the transition image of a canonical level cocycle at `j`. The proof runs as follows.
  - Take any canonical `c₁` at `j`. Then `c · (transition c₁)⁻¹` pairs to `0` with every
    invariant character (`HasInvariant.mul`, `HasInvariant.inv'`), so by the first half of
    `LevelSecondCohomologyStatement` it is a coboundary `δb`.
  - Lift `b` along the surjective transition map (`transitionU_surjective` of
    `Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof`; `K` is separably closed of
    characteristic `0`, hence algebraically closed) to a locally constant `b'`.
  - The coboundary `δb'` is a cocycle (`isTwoCocycle_coboundary`) with vanishing pairings
    (first half of the statement again). So `c₁ · δb'` is canonical at `j`, and its
    transition image is `transition c₁ · δb = c`.
- `canonicalSeq`: a sequence of canonical level cocycles along a tower, each lifting the
  previous one, chosen by recursion.
- `exists_isCanonical_of_tower`: if every level carries a canonical level cocycle and these
  lift along transitions, a tower `T` yields an extension with the canonical class. The
  sequence `canonicalSeq` is a `CompatibleCocycles T`. Its limit `toUCocycle` has the required
  invariants at every level (`CompatibleCocycles.hasInvariant`), so its crossed product is
  canonical (`UCocycle.isCanonical_toUExtension`).
- `exists_isCanonical_of_levelSecond`: for a separable closure `K` of characteristic `0`
  with `IsLocalInvariant F K inv`, `LevelSecondCohomologyStatement` together with the
  additivity of `inv` and a cofinal tower of levels gives `∃ W : UExtension F K,
  W.IsCanonical inv`.

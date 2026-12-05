# Kummer lifts of finite coverings of punctured polydiscs

The module `Langlands.Analysis.SeveralComplex.KummerCoveringLifts` proves that a covering map
with finite fibres over a punctured polydisc becomes trivial after pulling back along a Kummer
map. Concretely, let `ι` be a finite index type, `S` a finite set of indices, `ε > 0`, and let
`puncturedPolydisc S ε` be the set of `w : ι → ℂ` with `‖w i‖ < ε` for all `i` and `w i ≠ 0`
for `i ∈ S`. For a map `p : E → ι → ℂ` that is a covering map over the punctured polydisc
(`IsCoveringMapOn`) and has finite fibres, there are an integer `N ≥ 1` and finitely many
continuous maps `lift α`, defined on the set `kummerDomain S ε N` of `w` with
`(w i ^ N)_{i ∈ S}` (the other coordinates unchanged) in the punctured polydisc, such that
`p ∘ lift α` is the Kummer map, every point of `E` over the punctured polydisc is a value of
some `lift α`, distinct `α` give distinct values at every point, and multiplying the coordinates
`i ∈ S` by `N`-th roots of unity permutes the lifts.

This is the topological input of the extension of finite coverings across a normal crossings
boundary in SGA 1, Exposé XII (arXiv:math/0206203v2), proof of Théorème 5.1, step c) (printed
p. 253). There a boundary point has a neighbourhood `V` in which the boundary is the union
of the first `p` coordinate hyperplanes. The complement `U` has fundamental group `ℤ^p`.
Each connected component of a finite étale covering of `U` is a quotient of a Kummer covering
`U[T_1, …, T_p]/(T_i^{n_i} - z_i)` by a subgroup of its Galois group `∏ ℤ/n_i ℤ`. The module
proves that any finite covering of the punctured polydisc `(D*)^S × D^(ι ∖ S)` becomes trivial
after pullback along `w ↦ (w i ^ N)_{i ∈ S}`. The proof uses a product of half-planes and discs
to construct the family of Kummer lifts that trivialises this pullback.

## Main definitions

- `puncturedPolydisc S ε` as above, and `logDomain S ε`, the set of `x : ι → ℂ` with
  `re (x i) < log ε` for `i ∈ S` and `‖x i‖ < ε` for `i ∉ S`, a convex open set.
- `expMap S x`, the exponential in the coordinates `i ∈ S` and the identity in the others; it
  maps `logDomain S ε` onto the punctured polydisc (`exists_expMap_eq`, `mem_logDomain_iff`).
- `logShift S n x`, translation by `2πi n i` in the coordinates `i ∈ S` (`n : ι → ℤ`);
  `logMap S w`, the principal logarithm in the coordinates `i ∈ S`; `logMapAt S w₀ w`, the
  branch `log (w₀ i) + log (w i / w₀ i)`, continuous near `w₀` when `w₀ i ≠ 0` for
  every `i ∈ S`. The map `scaleMap S N x` multiplies by `N` in the coordinates `i ∈ S`,
  and `rootShift S N k x` translates them by `2πi k i / N` for `N > 0`.
- `kummerExponents S N`, equal to `N` on `S` and to `1` off `S`, and
  `kummerDomain S ε N`, the preimage of the punctured polydisc under
  `kummerMap (kummerExponents S N)`.
- `kummerRoot S N w z` has coordinates `w i * (z i / w i ^ N) ^ (1 / N)` for `i ∈ S` and
  `z i` otherwise. For `N > 0` and `w i ≠ 0` for every `i ∈ S`, it gives a local inverse
  near `kummerMap (kummerExponents S N) w`.
- For a covering `p` over the punctured polydisc: `baseFibre p S ε`, the fibre over the image of
  the base point `logBase S ε` of `logDomain S ε`; `logLift hε hp α`, the unique lift of
  `expMap S` on `logDomain S ε` through `p` sending the base point to `α`;
  `monodromy hε hp n α`, the value of `logLift hε hp α` at the base point translated by
  `logShift S n`; `monodromyPerm hε hp n`, the same as a permutation of the base fibre;
  `kummerLift hε hp N α w = logLift hε hp α (scaleMap S N (logMap S w))` (extended by the
  constant `α` outside `logDomain S ε` as `logLiftExt`).
- `KummerLifts p S ε`, a structure collecting `N`, the finite index set `A`, the lifts
  `lift α`, an action `act k` of `k : ι → ℕ` on `A`, and the properties
  - `continuousOn_lift`: `lift α` is continuous on `kummerDomain S ε N`;
  - `map_lift`: `p (lift α w) = kummerMap (kummerExponents S N) w` there;
  - `exists_lift_eq`: every `e` with `p e` in the punctured polydisc is some `lift α w`;
  - `lift_rootsMul`: `lift α (rootsMul (kummerExponents S N) k w) = lift (act k α) w`, where
    `rootsMul` multiplies the coordinate `i` by `exp (2πi / m i) ^ k i`;
  - `eq_of_lift_eq`: `lift α w = lift β w` implies `α = β`;
  - `eventually_lift_kummerRoot`: `lift α (kummerRoot S N w (p e)) = e` for `e` near
    `lift α w`.

## Main results

- `existsUnique_lift`, `lift_unique`: lifts of `expMap S` on `logDomain S ε` through `p` exist
  and are determined by one value, because `logDomain S ε` is convex, hence contractible and
  locally path connected (Mathlib's `IsCoveringMapOn.existsUnique_continuousMap_lifts`).
- `exists_logShift_of_expMap_eq`: points with the same image under `expMap S` differ by some
  `logShift S n`.
- `kummerMap_kummerRoot`, `kummerRoot_kummerMap`, `eventually_differentiableAt_kummerRoot`.
- `logLift_logShiftOn`: `logLift α (logShift S n x) = logLift (monodromy n α) x`;
  `monodromy_add`, `monodromy_zero`, and `monodromy_card_nsmul`: the monodromy of `N • n` is
  trivial for `N` the order of the permutation group of the base fibre.
- `eventually_kummerRoot_eq` takes a continuous lift `g` of the Kummer map through `p` with
  `N > 0`. If `w` lies in the Kummer domain, then `g (kummerRoot S N w (p e)) = e` for
  `e` near `g w`.
- `nonempty_kummerLifts`: a covering map over `puncturedPolydisc S ε` with finite fibres has
  Kummer lifts.

## Proof

The covering `p` is pulled back to the convex set `logDomain S ε` along `expMap S`. For each
point `α` of the base fibre there is a unique lift `logLift α` with value `α` at the base point.
Since `expMap S` is invariant under `logShift S n`, the composite `logLift α ∘ logShift S n` is
again a lift, so it equals `logLift (monodromy n α)` by uniqueness. This gives
`monodromy (n + n') = monodromy n' ∘ monodromy n` and `monodromy 0 = id`, so `n ↦ monodromy n` is
a homomorphism from `ℤ^ι` to the permutations of the base fibre. Taking `N` to be the order of
this finite permutation group (`Nat.card`, positive because the base fibre is finite),
`pow_card_eq_one'` gives `monodromy (N • n) = id`, hence
`logLift α (logShift S (N • n) x) = logLift α x`.

Set `kummerLift α w = logLift α (scaleMap S N (logMap S w))`. Because `scaleMap S N` turns
`logShift S n` into `logShift S (N • n)`, the previous invariance gives
`kummerLift α (expMap S y) = logLift α (scaleMap S N y)` for every `y` with
`scaleMap S N y ∈ logDomain S ε` (`kummerLift_expMap`); here `exists_logShift_of_expMap_eq` is
applied to `logMap S (expMap S y)` and `y`. The properties of Kummer lifts follow from this
identity.

- At `w₀` in the Kummer domain, the coordinates indexed by `S` are nonzero since `N > 0`.
  Near `w₀`, `kummerLift α` equals `logLift α ∘ scaleMap S N ∘ logMapAt S w₀`, which is
  continuous at `w₀` by continuity of the logarithm branch there.
- Values over the Kummer map: `expMap S (scaleMap S N y)` is the Kummer map applied to
  `expMap S y` (`expMap_scaleMap`).
- Surjectivity: for `e` over the punctured polydisc choose `x ∈ logDomain S ε` with
  `expMap S x = p e`, and the lift through `e` at `x`; its value at the base point is a point `α`
  of the base fibre, and the lift is `logLift α` by uniqueness. With `y = x / N` in the
  coordinates of `S`, `kummerLift α (expMap S y) = logLift α x = e`.
- Roots of unity: `rootsMul (kummerExponents S N) k (expMap S y) = expMap S (rootShift S N k y)`
  and `scaleMap S N (rootShift S N k y) = logShift S k (scaleMap S N y)`, so
  `kummerLift α (rootsMul k w) = kummerLift (monodromy k α) w`; the action is `act k = monodromy k`.
- Distinct values: if `kummerLift α w = kummerLift β w`, the lifts `logLift α` and `logLift β`
  agree at one point, so they are equal, and evaluating at the base point gives `α = β`.
- Local inverse: `p` is a local homeomorphism at `lift α w` (`IsCoveringMapOn.isLocalHomeomorphOn`).
  The map `e ↦ lift α (kummerRoot S N w (p e))` is continuous at `lift α w`, takes the value
  `lift α w` there, and has the same image under `p` as `e`, so injectivity of `p` near
  `lift α w` gives `eventually_kummerRoot_eq`.

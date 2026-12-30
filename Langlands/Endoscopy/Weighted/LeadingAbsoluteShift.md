# Translating the geometric Lie filtration to the origin

Let `C : Chart R P` be a chart over the separable closure `Ω` of a nonarchimedean
local field `F`, and let `ord` be the extension valuation of `Ω` with values in
`WithTop ℝ`. This module reduces the support property of
`LeadingAbsoluteStatement` (module `LeadingAbsolute`) at an arbitrary position
`v : ToralPoint D ℚ` and depth `d` to the same property at the origin and
depth zero. The origin case is the proposition `Chart.OriginCore`.

## Torus points and translation

- `Chart.exists_shift_point v` gives a point `t` of the pinning torus with
  character values of valuation `v χ` for every character `χ`. The values come
  from `LocalField.exists_ord_eq_rat` on a basis of the character lattice. They
  are extended linearly and realized by a torus point through
  `EquivariantCharacterValueDescent.exists_characterValue_eq`.
- `Chart.splitBound_point_iff` shows that `t` carries the split bounds at
  `v` onto the bounds of the same depth at the origin. It multiplies the root
  coordinate at `a` by a scalar of valuation `v (root a)`, and
  `rootDepth 0 d a = rootDepth v d a + v (root a)`.
- `Chart.adjoint_point_toral` shows that torus points fix toral vectors.
- `Chart.conj_mem_splitStabilizer` shows how to conjugate the stabilizer
  of the bounds at the origin into the stabilizer of the bounds at `v`.
- By `Chart.splitBound_smul_iff`, a scalar of valuation `e` raises every split
  bound by `e`. `Chart.adjoint_eq_of_smul` cancels a nonzero scalar from a
  fixed-vector equation, and `Chart.adjoint_conj_point_toral` conjugates one
  by a torus point.

`Chart.OriginSupport z x` says that every `g` with `Ad(g⁻¹) x` integral at the
origin (`splitBound 0 0`) is `h · s`, where `h` fixes `z` and `s` stabilizes the
bounds at the origin. `Chart.support_of_originSupport` turns this property for
`c • z, c • x` with `ord c = -d` into the conclusion of the target at `v` and
depth `d`. It translates by `t`, rescales by `c`, applies the origin property,
and conjugates back.

## The leading pair at depth zero

- `TameGrading.le_ord_iff`, `TameGrading.lt_ord_iff` and
  `geometricPoint_eval` compare the graded valuation of the tame field with
  `ord`.
- In `leading_scaled`, for a leading pair `(Z₀, X₀)` of depth `d` with leading
  vector `Z`, and `ord c = -d`, the scaled leading part `c • Z₀` is integral.
  The scaled deeper part `c • X₀` has positive valuation. A root value of
  `c • Z₀` is zero exactly when the corresponding root value of `Z` is zero,
  and otherwise it has valuation zero. The last two facts use the
  `ToralLeading` and `central` fields of `LeadingPair`.

## The origin case

`Chart.OriginCore` asks for `OriginSupport (expand (H, 0)) (expand (H + H', 0))`
whenever

- `H` is integral,
- `H'` has positive valuation,
- the nonzero root values of `H` have valuation zero, and
- some integral linear form `θ₀` on the characters vanishes on a root of the
  chart exactly where `H` does.

`Chart.lattices` records that the character and cocharacter lattices of the
pinning torus are free of finite rank.

`Chart.leadingAbsolute_of_originCore` derives the conclusion of the target
from `Chart.OriginCore` and the invertibility of the order of the Weyl group
in the residue field. `toralLeviDirection` gives a cocharacter `ν` whose
pairing with a root vanishes exactly where the leading vector `Z` does. Then
`θ₀ χ = ⟨χ, ν⟩` (through the weight isomorphism `C.L.weight`) is the required
form for `H = c • Z₀`, by `leading_scaled`, and
`Chart.support_of_originSupport` finishes.

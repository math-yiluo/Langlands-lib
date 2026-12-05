# The regular Harris period quotient and the original level spaces

A regular Harris period (`HarrisRegularPeriod`) has a locally standard rational
form with twist unit `s`, a real complex structure for that form, and a finite
frame. The frame is a unit `w` of `𝔸_f ⊗ A` with `w · s · σ(w) = c` for some
`c ∈ 𝔸_f^×`. It is a frame of the twisted form and in general not a similitude
of the reference form. For each rational form class `i` the module chooses
the central representative `t_i` with its actual real and finite reference
units (`HarrisPeriodReference.chosen`). Write `w₀` for the finite reference
frame of `t_i`.

- `periodOfPositiveLevel` sends a point `(p, q)` of the positive double
  quotient at index `i` to the class of the period with form `t_i`, the Hodge
  structure of the domain point `p`, and the finite frame `q⁻¹ · w₀`
  (`AlgebraInvolution.RegularFormFrame.ofSimilitude`). Positive rational
  similitudes and right level elements preserve this class.
- The finite coordinate of a period `x` with form `s` is computed after
  rational transport to the chosen form. Choose `g ∈ A^×` and a positive
  rational `c` with `g · s · σ(g) = t_i · c`. Transport along `g` gives a
  period with form `t_i` and frame `w = x.frame · g⁻¹`, a frame of `t_i`. Its
  finite coordinate is the similitude `w₀ · w⁻¹`
  (`AlgebraInvolution.RegularFormFrame.toSimilitude`, used in
  `transportLevelPoint`). This coordinate determines `w` again through
  `ofSimilitude`, which gives surjectivity.
- Two representatives at index `i` with the same class differ by a rational
  congruence of `t_i`. Since `t_i` is central, the congruence is a positive
  rational similitude. The real and finite formulas then give the defining
  relation in the positive double quotient, which gives injectivity.
- `periodLevelEquiv` composes the inverse of the resulting bijection with the
  positive presentation of the actual level space. `periodLevelEquiv_classOf`
  computes it from any rational transport `g` as above.
- `periodLevelEquiv_translate`: right translation of the coordinate `q` by a
  group element `k` replaces the frame `q⁻¹ · w₀` by `k⁻¹ · q⁻¹ · w₀`. This is
  left multiplication of the frame by the inverse element, the formula for
  the original transporter. The index is the same at every level.

`exists_periodLevelEquiv_classOf_of_twist` describes the level coordinates of
periods with frozen finite data. Fix a period `x` and a rational transport
`g` from its form to the chosen form `t_i`. There is a finite coordinate `Q`
with the following property. Let `y` be a period with the finite frame of `x`
whose twist form is a positive rational multiple of the twist form of `x`.
Then `y` has level coordinate `(i, [p, Q])`, where `p` is the point of the
positive domain whose complex structure is the complex structure of `y`
conjugated by `g`.

This is the double quotient construction of R. E. Kottwitz, *Points on Some
Shimura Varieties Over Finite Fields*, J. AMS 5 (1992), §8, pp. 399–400,
with the original Harris level conventions. For a point whose rational
skew-Hermitian module is isomorphic to a chosen representative `V⁽ⁱ⁾`, an
isomorphism with `V⁽ⁱ⁾` is chosen. The level structure then becomes an
element of `G(𝔸_f)/K` and the complex structure a point of `X_∞`. Another
choice of isomorphism changes the pair by an element of `G⁽ⁱ⁾(ℚ)`. Here the
rational transport `g` plays the role of the isomorphism, and the reference
frame `w₀` fixes the identification of frames of `t_i` with group elements.

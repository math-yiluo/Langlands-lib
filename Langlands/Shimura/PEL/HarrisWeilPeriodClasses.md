# Classes of regular periods of Weil-framed complex actions

A complex point of the Harris tower gives a polarized complex abelian scheme
with a rational action and a finite-adelic Weil-compatible Tate frame. After
a choice of a rational regular frame and of a Riemann form, the corresponding
regular period (`HarrisRegularPeriod`) records the twist unit of the
normalized period form, the conjugated period complex structure and the frame
unit.

- `IsWeilFramePeriod f Ω η x` says that `x` is the regular period of the
  regular frame `f`, the Riemann form `Ω` and the Tate frame `η` in this sense.
- `baseChange_mul_similitude`, `exists_rat_of_frameForms` and
  `rat_pos_of_positive` are the form computations: two rational forms that
  become unit multiples of the reference form after right multiplication by
  units differing by a similitude are rational multiples of each other, and
  the multiple is positive when both forms are positive for the same real
  complex structure.
- `classOf_eq_of_formMultiple`: two regular periods have the same class when
  their twist units differ by a rational change of basis `g` and a positive
  rational scalar, their complex structures by conjugation with `g`, and their
  finite frames by `g` and a level element.
- `classOf_eq_of_weilFrames`: take two polarized complex actions, each with a
  Riemann form linked to its polarization by the finite Weil–Riemann formula
  (`hBX`, `hBY`; for every `n > 0` the finite Weil values at level `n` are
  `ζ_n^{Ω(x, y)}`), a Weil-compatible frame and a regular period of these
  data. Suppose the actions are related by an equivariant rational
  isomorphism `e` and `ηY(z) = e(ηX(z · b))` for every `z`, with `b ∈ K`. Then
  the two periods have the same class at `K`. The regular frames, the Riemann
  forms and the polarizations are otherwise arbitrary. The proof compares the
  frames by a rational change of basis; the two normalized forms are then
  rational multiples of each other, and the multiple is positive because both
  forms are positive for the same complex structure.

This is the well-definedness of the map from isogeny classes of level data to
points of the double coset space in R. E. Kottwitz, *Points on Some Shimura
Varieties Over Finite Fields*, J. AMS 5 (1992), §8, pp. 398–400.

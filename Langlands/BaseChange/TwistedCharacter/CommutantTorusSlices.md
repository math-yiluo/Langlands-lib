# Power-shifted slice points in a common torus of a commutant

Let `F` be a nonarchimedean local field of characteristic zero, `y ∈ GL_n(F)` semisimple with
commutant `O[y]` identified with `∏ᵢ M_{dᵢ}(Kᵢ)` by `eA`, and let fields `Tᵢ` of degree `dᵢ` over
`Kᵢ` embed in the factors by `ιM`, with `κ ∈ ∏ᵢ Tᵢ` mapping to `y`. For `a ∈ ∏ᵢ Tᵢ` let
`u ∈ O[y]ˣ` be a unit with `u - 1` the image of the power shift `(1 + a)^l - 1`.

## Main declarations

- `commutantFixedCentralizerEquiv y`: the fixed algebra of conjugation by `y`
  (`adjointFixedAlgebra`) is the commutant of `y`.
- `powerShift_commonSubfieldToMatrix`: the power shift commutes with the embedding of `∏ᵢ Tᵢ`.
- `val_eq_of_powerShift`: such a unit `u` is the image of `(1 + a)^l`.
- `orbitalIntegralConverges_of_powerShift` (**convergence at power-shifted slice points**): the
  orbital integrals of `u - 1` in `O[y]` converge for every quotient measure that is finite on
  compact sets.
- `eventually_isRegularSemisimple_powerShift` (**regularity at power-shifted slice points**): let
  `N` be a neighbourhood of zero in `∏ᵢ M_{dᵢ}(Kᵢ)` on which the power shift does not change the
  commuting units. For `a` near zero whose coordinates generate the `Tᵢ`, the matrix `u y` is
  regular semisimple.

## Proofs

Convergence: `u - 1` lies in the image `C` of `∏ᵢ Tᵢ` in `O[y]`, a reduced commutative subalgebra,
and the Library's convergence of orbital integrals at elements of reduced subalgebras
(`semisimpleOrbitalConvergence`) applies.

Regularity: the semisimple slice of `y` (`exists_twistedSliceCommutant`, for the trivial
automorphism) gives a neighbourhood `V` of zero in `O[y]` such that for `u - 1 ∈ V` every matrix
commuting with `u y` lies in `O[y]` and commutes with `u`. By continuity of the power shift, for
`a` near zero `u - 1 ∈ V` and the image of `a` lies in `N`. A matrix commuting with `u y` then
commutes with `u`, hence with the image of `a` (power shift hypothesis on `N`), hence lies in the
image of `∏ᵢ Tᵢ`, which is commutative. Then `isRegularSemisimple_of_commute_mem_range` concludes.

## Origin

Standard facts on semisimple descent: near a semisimple element, centralizers of nearby elements
of the slice lie in the centralizer of the element (Harish-Chandra's descent; see J. Arthur and
L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, §3).

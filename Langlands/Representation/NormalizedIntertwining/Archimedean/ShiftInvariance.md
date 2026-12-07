# Shift invariance of the adjacent archimedean intertwining operators

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.ShiftInvariance`.

Fix `F` with `RCLike F` (`ℝ` or `ℂ`), a block shape `B` of `N`, blocks `π`, and an adjacent
transposition `τ = Equiv.swap i j` of the blocks, `j = i + 1`. Write `τB = permutedShape B τ`,
`τπ = permutedBlocks τ π`, `τs = permutedParameter τ s`, `w_d = exponentWeight B d` for the
Gram-determinant weights of the module `Archimedean.CompactWeights`, and
`E_{s→t} = changeExponents B π s t` for multiplication by `w_{t-s}`, which does not change
compact pictures.

The only inversion of `τ` is `(i, j)`. So the intertwining integral `M(τ, π, s)` of
Mœglin–Waldspurger (§I.1) and the normalizing factor `r(τ, π, s)` see the exponents `s_i`,
`s_j` only through `s_i - s_j`, and the other exponents only through the inducing character.
The module proves the resulting shift invariance: for `u` with `u_i = u_j`, the compact
pictures of `M(τ, π, t + u)` and `M(τ, π, t)` agree, and so do those of `N(τ, π, t + u)` and
`N(τ, π, t)`. The statements clear the denominators of the presentations and hold at every
`t`.

## Definitions

- `tailPadding B r X`: the matrix with the entries of `X` on the coordinates of the blocks
  with index at least `r` and the identity elsewhere. By `tailGram_eq_det_tailPadding`, the
  Library's `tailGram B r g` is the determinant of `tailPadding B r (g gᴴ)`.
- `IsTailTriangular B r h`: the rows of `h` in the blocks `≥ r` vanish in the columns of the
  blocks `< r`.
- `blockStart B r`: the first coordinate of the block `r`, `∑_{l < r} N_l`.

## Main results

Tail Gram determinants:

- `exponentWeight_eq_tailGram`: `w_d(g) = exp (∑_l [F:ℝ]/2 · (log G_l(g) - log G_{l+1}(g)) d_l)`
  with `G_r = re (tailGram B r)`; this is the definition of `exponentWeight`.
- `tailPadding_mul`, `tailGram_mul_of_isTailTriangular`: if `h` is tail triangular for `r`,
  then `tailPadding` is multiplicative on `h X` and
  `tailGram B r (h g) = |det (tailPadding B r h)|² · tailGram B r g`.
- `normSq_det_tailPadding_of_unitary`, `det_tailPadding_of_upper`: the padded determinant has
  absolute value one for a tail-triangular unitary `h`, and equals one for an upper
  unitriangular `h`.
- `radicalMatrix_apply_of_lt`, `radicalMatrix_apply_self`: block unipotent matrices are upper
  unitriangular.
- `le_coordinateBlock_iff`: a coordinate lies in a block `≥ r` exactly when it is at least
  `blockStart B r`.

The adjacent transposition:

- `blockStart_permutedShape_swap`, `le_coordinateBlock_permutedShape_swap_iff`,
  `tailGram_permutedShape_swap`: for `r ≠ j`, the blocks `≥ r` of `B` and of `τB` cover the
  same coordinates, so the tail Gram determinants of `B` and `τB` at `r` agree.
- `sum_differences_congr`: a weighted sum `∑_l c (L_l - L_{l+1}) d_l` does not depend on
  `L_j` when `d_i = d_j`.
- `exponentWeight_congr_of_tailGram`: for `d_i = d_j`, `w_d(g) = w_d(g')` when the tail Gram
  determinants of `g` and `g'` agree at every `r ≠ j`.
- `permutedParameter_swap_eq`, `exponentWeight_permutedShape_swap`: for `d_i = d_j`,
  `τd = d` and the weight of `d` for `τB` equals `w_d`.
- `weylRepresentative_inv_apply`, `weylRepresentative_inv_unitary`: the entries of `w_σ⁻¹` (a
  signed permutation matrix), and its unitarity.
- `isTailTriangular_weylRepresentative_inv`: for `r ≠ j`, `w_τ⁻¹` is tail triangular, since
  `τ` exchanges two blocks on the same side of `r`.
- `inversionRadical_apply_of_lt`, `inversionRadical_apply_self`: `n(x)` is upper
  unitriangular.
- `tailGram_weyl_radical_mul`: for `r ≠ j`, `tailGram B r (w_τ⁻¹ n(x) g) = tailGram B r g`.
- `exponentWeight_weyl_radical_mul`: for `u_i = u_j`, `w_u(w_τ⁻¹ n(x) g)` equals the weight
  of `τu` for `τB` at `g`.

Intertwining operators:

- `permutedParameter_add_sub`, `mem_swap_inversions`, `swap_chamber_open_nonempty`: `τ`
  commutes with differences of parameters, its only inversion is `(i, j)`, and the chamber
  `c < Re(t_i - t_j)` is open and nonempty.
- `intertwiningIntegral_changeExponents`: if `A` and `A'` are the intertwining integrals at `t`
  and `t + u`, `u_i = u_j`, then `A' (E_{t→t+u} f) = E'_{τt→τ(t+u)} (A f)`, where `E'` changes
  the exponents of `τπ`.
- `unnormalized_shift_cleared`: for a presentation `P₀` of `M(τ, π, ·)`
  (`IsUnnormalizedPresentation`), `u_i = u_j`, every `t` and every `f ∈ I(π, 0)_K`,
  `P₀.den t • cpt (P₀.num (t + u) (E_{0→t+u} f)) = P₀.den (t + u) • cpt (P₀.num t (E_{0→t} f))`,
  with `cpt = compactRestriction`.
- `normalizingNumerator_swap_add`, `normalizingDenominator_swap_add`: the numerator and the
  denominator of `r(τ, π, ·)` are unchanged by such shifts.
- `normalized_shift_cleared`: the same identity for a normalized presentation `P` of
  `N(τ, π, ·)` (`IsNormalizedPresentation`), under the hypothesis `hN`: for every family
  `ds : Fin B.length → List S.Param` of lists of parameters of the system `S` (not only for
  Langlands parameters of the blocks `π`), the numerator `normalizingNumerator S τ ds` of
  `r(τ, π, ·)` does not vanish identically.

## Proofs

*The weights along the integrand.* The integrand of `M(τ, π, t)` is
`f(w_τ⁻¹ n(x) g)`. The matrix `w_τ⁻¹` is a signed permutation matrix that only moves
coordinates inside blocks `i` and `j`, and `n(x)` is upper unitriangular. For every block
boundary `r ≠ j` both are tail triangular, with padded determinants of absolute value one.
So `tailGram B r` is invariant under left multiplication by `w_τ⁻¹ n(x)`. The weight `w_u`
depends on the tail Gram determinants at all `r`, but the coefficient of the one at `j` is
`u_j - u_i = 0`. Hence `w_u(w_τ⁻¹ n(x) g) = w_u(g)`. The tail Gram determinants of `B` and `τB`
agree away from `j` and `τu = u`, so `w_u = w_{τu}` for the shape `τB`.

*The integral identity.* For `f ∈ I(π, t)`, the integrand of `M(τ, π, t + u)` at `w_u f` is
`w_u(w_τ⁻¹ n(x) g) f(w_τ⁻¹ n(x) g) = w_{τu}(g) f(w_τ⁻¹ n(x) g)`, with `w_{τu}` for `τB`. Taking
the constant out of the integral gives `intertwiningIntegral_changeExponents`.

*Unnormalized presentations.* With `c` from `IsUnnormalizedPresentation`, the chamber
`c < Re(t_i - t_j)` is open, nonempty and invariant under the shift. On it both `t` and
`t + u` are regular and the values are the integrals, so the integral identity and the
invariance of compact pictures under `E` give the identity there. Through the chart
compatibility, its compact-chart coordinates are entire in `t`, and the identity theorem
`Langlands.Analysis.eq_of_differentiable_eqOn_open` extends it to every `t`.

*Normalized presentations.* Write `X(s)`, `Y(s)` for the compact pictures of
`P.num s (E_{0→s} f)` and `P₀.num s (E_{0→s} f)`, and `n`, `d` for the numerator and the
denominator of `r(τ, π, ·)`. The defining identity `(n P₀.den) X = (P.den d) Y` and the
unnormalized identity, together with the invariance of `n` and `d`, give the claimed
identity multiplied by `n(s) P₀.den(s) P₀.den(s + u)`. This entire function does not vanish
identically, by `hN` and the density of the nonzeros of entire functions
(`dense_ne_zero_of_differentiable`). So the claimed identity holds on a nonempty open set,
and the identity theorem extends it to every `t`.

## Origin

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: the intertwining integral `M(σ, π, s)` and the normalized
  operator `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, with `r` a product over the inversions
  `(i, j)` of `σ` of functions of `s_i - s_j`.
- The shift invariance and its proof through the Gram-determinant weights are internal to the
  Library. In the literature the invariance comes from induction in stages (J. Arthur,
  *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal. 84 (1989),
  Theorem 2.1, property (R3), printed pp. 28–29): the operator of an adjacent transposition is
  induced from the Levi subgroup in which the two blocks are merged, and a shift with
  `u_i = u_j` is a twist by a character of that Levi subgroup.

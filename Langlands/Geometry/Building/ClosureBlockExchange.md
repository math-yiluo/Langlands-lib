# Exchange of two-factor blocks up to closure

Throughout, `M` is a group with a topology in which each left and each right translation is
continuous (`SeparatelyContinuousMul`). This covers the rational points of a group scheme over a
field with the rational Zariski topology: each left or right translation of the rational points
is induced by a morphism of schemes, hence continuous. Only this separate continuity is used.

## Closure calculus

- `set_mul_closure_subset`: `A · closure S ⊆ closure (A · S)`. Each element of the left side is
  `a x` with `x` in the closure of `S`, and left translation by `a` is continuous, so it sends
  `closure S` into the closure of `a S ⊆ A S`.
- `closure_mul_set_subset`: `closure S · A ⊆ closure (S · A)`, in the same way with right
  translations.
- `subset_closure_trans`: from `X ⊆ closure Y` and `Y ⊆ closure W` follows `X ⊆ closure W`,
  because the closure of `W` is closed and contains `Y`. This holds in any topological space.
- `left_mul_subset_closure`, `right_mul_subset_closure` and `mul_subset_closure_mul`: an
  inclusion `X ⊆ closure Y` gives `L X ⊆ closure (L Y)`, `X R ⊆ closure (Y R)` and
  `L X R ⊆ closure (L Y R)` for fixed sets `L` and `R`.

## Block exchange

`twoFactorBlockExchange_closure` takes subgroups `A, B, C, D, P, Q, Z` of `M` with
`P = A B` and `Q = C D` as sets, `A, B ≤ P`, `C ≤ Q`, and `Z` in the normalizers of `P` and
`Q`. It assumes the four constituent exchanges up to closure:

- `A C ⊆ closure (C Z A)`,
- `B C ⊆ closure (C Z P)`,
- `A D ⊆ closure (Q Z A)`,
- `B D ⊆ closure (D Z B)`,

and concludes `P Q ⊆ closure (Q Z P)`.

The proof follows the set calculation of `twoFactorBlockExchange` in
`Langlands.Geometry.Building.MoyPrasadBlockExchange`, which proves the same statement with exact
inclusions. Since `Z` normalizes `P` and `Q`, `P Z = Z P` and `Q Z = Z Q`, and these give the
absorption `R Z P Z P = R Z P` for any set `R`. Each use of a constituent inclusion in the exact
calculation is replaced by the closure calculus above:

1. `P D = A (B D) ⊆ closure (A D Z B) ⊆ closure (Q Z A Z B) ⊆ closure (Q Z P)`, using `BD`,
   then `AD` multiplied on the right by `Z B`, then `A, B ≤ P` and absorption.
2. `P Q = A (B C) D ⊆ closure (A C Z P D) ⊆ closure (C Z A Z P D) ⊆ closure (C Z P D)`, using
   `BC` multiplied by `A` and `D`, then `AC` multiplied on the right by `Z P D`, then `A ≤ P` and
   absorption.
3. `C Z P D ⊆ closure (C Z Q Z P) ⊆ closure (Q Z P)`, using step 1 multiplied on the left by
   `C Z`, then `C ≤ Q`, `Q Z = Z Q` and `Q Q = Q`, `Z Z = Z`.

Steps 2 and 3 compose by `subset_closure_trans`.

## Origin

The block calculation is the closure analogue of the Library's exact `twoFactorBlockExchange`
in `Langlands.Geometry.Building.MoyPrasadBlockExchange`. The constituent exchanges it combines
are rank-one inputs of the kind supplied by Lemma 7.3.11 of Kaletha and Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), printed p. 249 (PDF p. 280).

In the special fibre of an integral model the closure version is part of an alternative
verification of hypothesis (4) of Lemma 8.5.4 in the proof of Theorem 8.5.2 of the same book.
There some constituent exchanges are available only up to Zariski closure. The source itself
does not use such exchanges: on printed p. 313 (PDF p. 344) it obtains the factorization in the
cell by comparing tangent spaces and intersecting open images.

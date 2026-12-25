# Proof of local vanishing of nonnegative character coefficients

`heckeLocal` proves [HeckeLocalStatement](HeckeLocal.md), the conditional
form of Lemma 3.5.2 of Arthur, *The Endoscopic Classification of
Representations*, §3.5, pp. 157–160. The proof uses only the definitions
in [HeckeLocal](HeckeLocal.md) and finite sums, and it has three steps.
They follow the three conclusions of the statement, and each is a separate
theorem in the namespace `LocalFamily.Expansion.Rows`. The orbital pairs,
lifted traces and operator traces are used only through the hypotheses
`Interpolates`, `Sections` and `Expands`.

## Realizing an orbit row on a finite list

`entry_realized_on_finset` proves the first conclusion. Fix an orbit `o`
and take the bound `b` and the set `V ∋ o` given by `Sections` at `o`. Let
`U` be a finite set of indices and let `W` be the union of the finite sets
`terms l` for `l ∈ U`. For each Levi coordinate `m`, the orbit labels on
`m` that occur in `W` form the finite set `S m`. It is the preimage of the
image `orbit '' W` under the injective map `Sigma.mk m`, so no transport
of labels along equalities of coordinates is needed. `Interpolates`
gives a test `g m` whose reference trace is `1` at the label of `o` and `0`
at every other label of `S m`. On a coordinate different from that of `o`
all the prescribed values are `0`.

Apply `Sections` to the list `W` and the tests `g`. This gives a compatible
family `X` with `b.Contains X` and, for every `j ∈ W`,
`trace j X = if orbit j = o then 1 else 0`. On `V` this holds by the choice
of `g`. Off `V` the trace vanishes, and `orbit j ≠ o` because `o ∈ V`. The
hypothesis of `Sections` that `V` lies on the coordinate of `o` is not
used. For `l ∈ U` the expansion `Expands` then reads

\[
 \chi_l(X)=\sum_{j\in T_l} n_{lj}\gamma_j\,[o(j)=o]=a_o(l),
\]

which is `R.entry o l`. The bound `b` was chosen before `U`.

## Finite support and realization on all indices

`contribution_realized` proves the second conclusion. Let `b` be the bound
of the first step for `o`, and let `Bounded` give a finite set `U` of
indices outside which `term l X = 0` for every `X` with `b.Contains X`.
For `l ∉ U` apply the first step to `{l}`. The resulting family `X`
satisfies `c_l a_o(l) = c_l χ_l(X) = term l X = 0`. So the support of
`contribution o` lies in `U` and is finite. Now apply the first step to
`U` itself. The family obtained has `term l X = c_l a_o(l)` for `l ∈ U`
by the choice of `X`. For `l ∉ U` both sides vanish.

## The orbit equations (3.5.8)

Assume `Bounded` and that `∑' l, term l X = 0` for every compatible family
`X`. Take the family of the second step for `o`. Its terms are the values
of `contribution o`, so `∑' l, contribution o l = 0` by `tsum_congr`. This
is (3.5.8).

## Vanishing of the coefficients

`coeff_eq_zero_of_rows` derives `c_l = 0` from these equations, from the
finiteness of the supports, from `FiniteBlocks` and from `Triangular`.
Inequalities in `ℂ` are those of the scoped `ComplexOrder`. Under it,
`0 < z` means that `z` is a positive real number, and it is compatible
with sums and products.

Suppose `c_{l₀} ≠ 0`. `FiniteBlocks` at the leading orbit of `l₀` gives a
finite set `B` of orbits. Let `B'` be the subset of orbits in `B` that are
the leading orbit of some index with nonzero coefficient. It contains the
leading orbit of `l₀`. Choose `t₁ ∈ B'` of maximal `norm`. Then, among the
elements of `B'` whose `norm` equals that of `t₁`, choose `o` of minimal
`dim`. Fix an index `l'` with `c_{l'} ≠ 0` whose leading orbit is `o`.

Let `l` have `c_l ≠ 0`, and let `j ∈ terms l` satisfy `orbit j = o` and
`n l j ≠ 0`. By the closure property of `B`, the leading orbit of `l` lies
in `B`, hence in `B'`. `Triangular` gives `norm o ≤ norm (leading l)`, and
maximality gives the reverse inequality, so the two norms agree. Then
`Triangular` gives `dim (leading l) ≤ dim o`, and minimality gives the
reverse inequality, because `leading l` has the extremal norm. With equal
norm and dimension, `Triangular` forces `0 < n l j`.

So every summand `[orbit j = o] n_{lj} γ_j` of `entry o l` is nonnegative
when `c_l ≠ 0`, because `γ_j > 0`. Since `c_l ≥ 0`, every value
`contribution o l` is nonnegative, and it is `0` when `c_l = 0`. For `l'`
the summand at `head l'` is strictly positive. Indeed `orbit (head l') = o`
by definition of `leading`, and `n l' (head l') ≠ 0` by `diagonal`. Hence
`contribution o l' > 0`, because `c_{l'} > 0`. The support of
`contribution o` is finite, so `tsum_eq_sum` turns the series into a
finite sum of nonnegative terms containing the positive term at `l'`. The
sum is therefore positive, which contradicts (3.5.8) for `o`. Hence every
`c_l` vanishes.

`heckeLocal` assembles the three steps.

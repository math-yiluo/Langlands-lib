# Reduction of the vanishing of regularized Levi integrals to its two steps

Module `Langlands.Global.AdelicEisensteinRegularizedPairingVanishingReduction`, namespace
`Langlands.Global`. Imports:

- `Langlands.Global.AdelicEisensteinRegularizedPairingVanishingStatement`, for the conclusion
  `EisensteinRegularizedPairingVanishingStatement`;
- `Langlands.Global.AdelicEisensteinRegularizedPairingDefinedStatement`, for
  `EisensteinRegularizedPairingDefinedStatement`;
- `Langlands.Global.AdelicEisensteinRegularizedPairingValueVanishingStatement`, for
  `EisensteinRegularizedPairingValueVanishingStatement`.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
Math. Proc. 13 (2011), 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`: the proof of Proposition 5 (§6,
printed p.323), which first shows that the regularized integral, where it is defined, vanishes
for parameters in general position, and then that it is defined for parameters in general
position. Provenance: the reduction follows the structure of that proof; its two steps are the
two premises, for the Levi component `M_Q` as in
`EisensteinRegularizedPairingVanishingStatement`.

## Results

- `subset_closure_diff_union`: for subsets `Y`, `Z₁`, `Z₂` of a topological space, if `Y ∩ Z₁`
  is closed, `Y ⊆ closure (Y ∖ Z₁)` and `Y ⊆ closure (Y ∖ Z₂)`, then
  `Y ⊆ closure (Y ∖ (Z₁ ∪ Z₂))`. That is, the union of a set whose trace on `Y` is closed with
  empty interior in `Y` and a set whose trace on `Y` has empty interior in `Y` again has trace
  with empty interior in `Y`.
- `EisensteinRegularizedPairingVanishingReductionStatement`, a proposition: the implication
  `EisensteinRegularizedPairingDefinedStatement →
  EisensteinRegularizedPairingValueVanishingStatement →
  EisensteinRegularizedPairingVanishingStatement`.
- `eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing`: from
  `EisensteinRegularizedPairingDefinedStatement` and
  `EisensteinRegularizedPairingValueVanishingStatement`, the statement
  `EisensteinRegularizedPairingVanishingStatement`.
- `eisensteinRegularizedPairingVanishingReduction`: proof of
  `EisensteinRegularizedPairingVanishingReductionStatement`, which is the previous theorem.

## Proofs

`subset_closure_diff_union`. Let `y ∈ Y` and `o` an open set containing `y`. Since `y` lies in
the closure of `Y ∖ Z₁`, there is `y' ∈ o ∩ Y` with `y' ∉ Z₁`. The set `o ∖ (Y ∩ Z₁)` is open,
because `Y ∩ Z₁` is closed, and contains `y'`. Since `y' ∈ Y` lies in the closure of `Y ∖ Z₂`,
there is `y''` in `o ∖ (Y ∩ Z₁)` with `y'' ∈ Y` and `y'' ∉ Z₂`. Then `y'' ∉ Z₁` (as
`y'' ∈ Y` and `y'' ∉ Y ∩ Z₁`), so `y'' ∈ o ∩ (Y ∖ (Z₁ ∪ Z₂))`. By `mem_closure_iff`, `y` lies in
the closure of `Y ∖ (Z₁ ∪ Z₂)`.

`eisensteinRegularizedPairingVanishing_of_defined_of_valueVanishing`. The three statements have
the same binders and hypotheses. After introducing them, the two premises applied to the same
data give sets `Z_A` (definedness) and `Z_B` (vanishing of values), each with closed trace on `Y`
and `Y ⊆ closure (Y ∖ Z)`. The proof takes `Z = Z_A ∪ Z_B`:

- `Y ∩ (Z_A ∪ Z_B) = (Y ∩ Z_A) ∪ (Y ∩ Z_B)` (`Set.inter_union_distrib_left`) is closed as a union
  of two closed sets;
- `Y ⊆ closure (Y ∖ (Z_A ∪ Z_B))` by `subset_closure_diff_union`;
- for a compact set `C`, the premises give thresholds `c_A` and `c_B`, and the proof takes
  `c₀ = max c_A c_B`. For `y ∈ C` outside `Z_A ∪ Z_B` and the remaining data with
  `c₀ < α(T)` for all simple relative roots `α`, also `c_A < α(T)` and `c_B < α(T)`. The first
  premise gives a value `v` with `HasRegularizedLeviTruncatedInnerProduct … 0 v`, the second
  gives `v = 0`, and so `HasRegularizedLeviTruncatedInnerProduct … 0 0`.

Nothing else is used: the reduction is independent of the analytic content of the premises.

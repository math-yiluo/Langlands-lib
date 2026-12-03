# Integer normalization of the prolonged valuation

Let `v` be a surjective multiplicative integer valuation on a field `k` whose
valuation ring is Henselian, and let `L/k` be finite separable. The additive
prolongation of `v` has finite value group `cℤ` with `c > 0`. Its ramification
index `e` is specified by `e c = 1`, as in `ChevalleyValueLattices`.

`henselianExtensionValuation` assigns a nonzero element of prolonged value `nc`
the multiplicative value `exp(-n)` in `WithZero (Multiplicative ℤ)`. It assigns
zero the value zero. Positivity of `c` reflects order comparisons, so the
valuation inequalities follow from the additive prolongation. The exact
attained lattice gives surjectivity. On `k` the valuation sends `x` to `v(x)^e`,
and its positive additive order on `Lˣ` is `e` times the prolonged order.

The valuation ring equals `henselianSeparableIntegers` for the base
prolongation. This ring is a finite local algebra over the Henselian valuation
ring of `k`, so it is Henselian. If `M/L/k` is a tower with `M/L` finite separable,
the real prolongation from the normalized valuation of `L` is `e` times the
prolongation from `k`, with infinity preserved. The proof compares the two
values by applying the field norm and uses transitivity of norms and
multiplicativity of the degrees. It applies without normality of either step.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §6.5 and §7.9.2 use
one common prolongation of the valuation. This construction gives the field
normalization comparison needed to express their scalar extension in integer
orders on both fields.

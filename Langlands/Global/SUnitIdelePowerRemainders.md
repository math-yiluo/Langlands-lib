# `n`-th power remainders of `S`-unit ideles

Let `K` be a number field, `S` a finite set of finite places and `n > 0`. This module proves that the `S`-unit ideles are, up to `n`-th powers, contained in a fixed compact set. An `S`-unit idele here is one whose coordinates have norm one at every finite place outside `S`.

## Main result

`exists_isCompact_sUnit_power_remainders`: there is a compact set `C` of ideles of `K` with the following property. Every idele `t` with `‖t_v‖ = 1` at every finite place `v ∉ S` can be written `t = sⁿ q` with `s` an idele and `q ∈ C`.

No invariance under the principal ideles is used. The remainder is taken place by place: archimedean places, the places of `S`, and the integral units off `S`.

## Proof

- `exists_pow_remainder`: let `L` be a normed field with an element `a` with `0 < ‖a‖ < 1`. Every unit `y` of `L` is an `n`-th power times a unit whose norm lies in `[‖a‖ⁿ, 1]`. Its `n`-th root `s` is an integer power of `a`.
- `isCompact_annulus`: if the closed unit ball of `L` is compact, then the units of norm in `[c, 1]`, for `c > 0`, form a compact set. The lemma states this inside any subgroup of units containing them.
- `exists_isCompact_infinite_remainders`: at an archimedean place, `a = 1/2` and the compactness of the closed unit ball of the completion give a compact set of remainders.
- `exists_isCompact_finite_remainders`: at a finite place `v` the same is done in the factor `localFactor K S v` of `Langlands.Global.Arithmetic.SUnitIdeleTopology`. This factor is all units of `K_v` for `v ∈ S`, and the units of `𝒪_v` for `v ∉ S`. The compactness of `𝒪_v` makes the annulus compact.
- The `S`-unit ideles are isomorphic, as topological groups, to the product `model K S` of the archimedean units and the factors `localFactor K S v` (`productEquiv`). The idele `t` is in this group because its coordinates have norm one off `S`. The product of the local compact sets is compact by Tychonoff's theorem. Its image `C` under the continuous map `assemble` is compact. Choosing the local `n`-th roots coordinatewise gives `s` with `t (sⁿ)⁻¹ ∈ C`.

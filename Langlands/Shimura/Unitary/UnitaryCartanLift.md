# Restriction of degree-zero chart double-coset tests

The theorem `unitaryCartanLift` proves `UnitaryCartanLiftStatement c hp`. The unramifiedness hypothesis `hp` enters only through the two Iwasawa valuations `unitaryChartValuation c hp` and `chartValuation c hp _` and through the finiteness of the double coset `K t K` (`finite_doubleCosets c hp`), where `t` is the cocharacter point of a degree-zero cocharacter `m` and `K = c.level`. The positivity of the matrix size needed by `chartValuation` comes from `D.rank_gt_one`.

The proof works with the following steps.

1. Since the unitary level `J` is the preimage of `K` under the inclusion `j` of the unitary points, `j` induces an injection `U/J → G/K` of left coset spaces. This injection commutes with left translation by unitary points.
2. Let `f` be the indicator of the left cosets contained in `K t K`. The function `f` is supported on the image of the injection. A coset in the support is `k t K` with `k ∈ K`, and it equals `(k t k⁻¹) K` because `(k t k⁻¹)⁻¹ (k t) = k ∈ K`. The multiplier of `t` is one because `m` has multiplier exponent zero (`c.cocharPoint_multiplier`), so `k t k⁻¹` also has multiplier one. By `mem_range_unitaryLocalInclusion` it is then the image of a unitary point.
3. The pullback `b` of `f` along the injection is finitely supported. It is invariant under `J` because `f` is invariant under `K` (`heckeFun_smul`) and the injection commutes with translations. By step 2, the pushforward of `b` along the injection is `f`.
4. The two Satake sums are compared by linearity in the finitely supported function, reducing to a single coset. For a single coset `x J`, the unitary valuation of `x` maps under the inclusion of cocharacter lattices to the similitude valuation of `j x`, which holds by definition of `unitaryChartValuation`. Hence the image of the Satake transform of `b` is the Satake transform of `f`.

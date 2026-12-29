# Comparing ordered orbital sums with raw rational matching

`orderedOrbital` proves [OrderedOrbitalStatement](OrderedOrbital.md) for
one `LocalMatching` over a nonarchimedean local field of characteristic
zero. Fix a rational row $\delta$ and write $\gamma=C.\mathrm{row}(\delta)$
and $c_\delta=C.\mathrm{scale}(\delta)$. Let $R_\delta$ and $T_\delta$ be
the source and stable transversals chosen by `m.reps` and
`Y.S.representatives`. With the notation of [OrderedLevi](OrderedLevi.md)
for the ordered distributions, the two identities are
$$
\begin{aligned}
 F_\gamma(f) &= c_\delta \sum_{p\in R_\delta}
     \Delta_{\rm raw}(\delta,p)\,O_p^{\alpha,\omega}(u),\\
 S_\gamma(k) &= c_\delta \sum_{q\in T_\delta} O_q^{\rm aux}(v).
\end{aligned}
$$
The class bijections and the two pointwise comparisons `SourceTest` and
`TargetTest` are hypotheses.

## Transport on the quotients

For a measure-preserving measurable equivalence $e$ from $(I,\mu)$ to
$(J,\nu)$, `integral_transport` turns $a F(x)=b H(e(x))$ into
$a\int F\,d\mu=b\int H\,d\nu$. It pulls back the second integral by
`MeasurePreserving.integral_comp'` and moves the constants inside.
In `source_eq`, $a$ is the packet weight and $b$ is
$c_\delta\Delta_{\rm raw}(\delta,p)$. The rational integral uses the full
twisted centralizer and the source character. Reindexing the finite sum
by `C.source` gives the first identity, including the empty sum.

## Product tests

For a positive and a negative orbit term, `tensor_integral` evaluates the
tensor of their unweighted distributions on an arbitrary Schwartz–Bruhat
test $k$. By `Distribution.TensorProductProof.exists_eq_sum_tensor`, write
$k=\sum_i f_i\otimes h_i$. Induction on the two quotient representatives
identifies each summand evaluated at the pair of conjugates with the
product of the corresponding orbit functions. Each factor is integrable
by `OrbitTerm.integrable`. With the supplied s-finite measures,
`Integrable.mul_prod` permits termwise integration of the finite sum.
`integral_prod_mul` gives the product of the integrals, exactly the value
of the tensor distribution by `Distribution.tensor_apply_tensor`.

In `target_eq`, `Distribution.tensorBilinear` expands the two weighted
rows into a sum over pairs. Exchanging the sums puts the positive index
first, as required by `C.target`. For each pair the product integral just
computed carries the product of the two weights. Applying
`integral_transport` to `TargetTest` gives $c_\delta$ times the auxiliary
integral on the quotient downstairs. The bijection `C.target` counts each
stable representative once, which proves the second identity.

## Matching

[Raw matching](../Transfer/Matching.md) gives equality of the two raw sums
for the chosen transversals. Multiplying by $c_\delta$ and using the
identities above gives ordered matching since `C.covers` reaches every
ordered row.

Conversely, ordered matching gives equality of the chosen raw sums by
cancelling the unit $c_\delta$. Apply the hypothesis
`Transfer.MatchingStatement` with `m.measures`, the convergence proofs
`X.d` and `Y.s`, and `m.reps`. Its conversion formulas multiply both sums
by the same square root of the projected discriminant. The normalized
rows therefore agree without any division by that square root. The
matching equivalence in the same hypothesis now gives `Transfer.Matches`
for all transversals.

# Proof of the classical Levi character comparison

The module `Langlands.Endoscopy.Tempered.ClassicalLeviComparisonProof`
proves `ClassicalLeviComparisonStatement` as the theorem
`classicalLeviComparison`, in all universes of the statement. The proof
supplies the hypotheses of `fullLeviComparison` (proved in
`FullLeviComparisonProof`) and computes its normalized target with
`leviTargetRestriction` (proved in `LeviTargetRestrictionProof`). The
orbital part of `leviProductTransfer` (proved in
`LeviProductTransferProof`) turns factor matches into product matches.
The proof route is internal to the Library; the statement's page gives
the sources of the comparison.

Write $s_M$ for `idx` and $t_i$ for `t i`. Both $s_M$ and
$\prod_i t_i$ are positive: $s_M$ by cases on the kind of the packet
table's group, and the product because every $t_i$ is positive.

## Two auxiliary lemmas

`pureSpan`. Let `pull` be a linear equivalence from tests on a finite
product $\prod_i H_i$ to tests on `L`, and let `Match` be a relation
between product tests and targets. If every pure tensor
`SchwartzBruhat.piTensor f` has a match, then the images under `pull` of
all matched tests span all tests on `L`. Every test on `L` is `pull` of
a product test. Pure tensors span the product tests by
`SchwartzBruhat.span_piTensor`, and induction on this span keeps the
image in the span of the matched images.

`commonOnComponent`. Let `N` be an open subgroup of `M` with
`β : L ≃ₜ* N`, let `χ` be one on `N` and minus one off `N`, and suppose
that every `A₀ ξ` depends only on the restriction of a test to `N`.
Suppose a family `S` spans the tests on `L` and that the extension by
zero (`cosetTest N hN 1` after pullback by `β⁻¹`) of every member of `S`
has a target `g` with `A₀ ξ = D₀ ξ g` for all `ξ`. Then every test `f`
on `M` has one target `g` that matches both `f` and its weighting
`Character.weightedTest χ hloc f`.

Induction on the span of `S` gives a matching target for the extension
by zero of every test on `L`; the target of a sum or scalar multiple is
the sum or scalar multiple of targets. Given `f`, restrict it to the
closed subgroup `N`, pull it back along `β` to a test `l` on `L` and
extend `l` by zero again. The resulting test agrees with `f` on `N`.
Since `χ` is one on `N`, it also agrees there with the weighting of `f`
by `χ`. The support hypothesis then shows that the target of `l` matches
both tests.

## Steps of the proof

1. *Continuity of the factor automorphisms.* Each `θ i` equals the
   composite of the insertion `Pi.mulSingle i`, the inverse of the chart
   `α`, `w.levi`, `α` and evaluation at `i`. All of these are
   continuous, so `θ i` is continuous; `leviProductTransfer` needs this.
2. *Spanning by product matches.* A connected product match is a pair
   $(f,g)$ with `O.productSum γ f = E₁.productSum γ g` for all `γ`. For a
   pure tensor $f=\bigotimes_i f_i$, choose a factor match $g_i$ for each
   $f_i$ from the hypothesis on factor sums. The orbital part of
   `leviProductTransfer` shows that `SchwartzBruhat.piTensor g` matches
   $f$. By `pureSpan` the pullbacks `pull f` of the matched tests span
   all tests on `P.M`.
3. *Product matches give full matches.* For a product match $(f,g)$,
   the formula for `A₀ ξ` on `src f` and the formula for `D₀ ξ` on
   `tgt g` turn equality of the orbital sums into
   `A₀ ξ (src f) = D₀ ξ (u • tgt g)` for every `ξ`, by linearity of
   `D₀ ξ`. So `src f` and `u • tgt g` match fully.
4. *Common full matches.* `commonOnComponent`, applied with the chart
   `β`, the spanning family of step 2 and the full matches of step 3,
   gives for every test `f` on `M` one full target for `f` and for its
   `χ`-weighting.
5. *The full comparison.* `fullLeviComparison` now applies, with the
   full source representations `ρ c` and their extensions `A c`, the
   chart `β` intertwining `w.levi` with `θ₀`, the splittings `S c`, the
   fixed classes `π`, the tags and the bijections `e c`, the extension
   `tgt`, the product matches, the scalar $u$, the source index $s_M$
   and the target index $\prod_i t_i$. It gives the transports `C d`,
   their compatibility $p\,C_d = A_c\,p$ with every intertwiner $p$, the
   identity with coefficient $u\prod_i t_i/s_M$ against
   $(\prod_i t_i)^{-1}\,T(\mathrm{tgt}\,g)$, and, for a nonempty packet
   and spanning matched tests, the equivalence of the unit identity with
   $u\prod_i t_i = s_M$.
6. *The restriction formula at every factor.* For $i \ne r$ this is a
   hypothesis of the statement. At $r$, the first part of
   `leviTargetRestriction`, applied to the positive and then the
   negative parameter and packet of `D.E x s`, says that the tensor of
   the two `packetAtZero` distributions equals $(t_p t_m)^{-1}$ times
   the tensor of the two `barePacketAtZero` distributions. Evaluated at
   `pairExtension Lp Lm δ f` and combined with the given formulas for
   $Q_r$ and for `F r` and with $t_r = t_p t_m$, it gives
   $Q_r(f) = t_r^{-1} F_r(\mathrm{chartExtension}\,f)$.
7. *The normalized target.* The second part of `leviTargetRestriction`,
   applied to the factorization of `T` on pure tensors and to the
   factor formulas of step 6, identifies
   $(\prod_i t_i)^{-1}\,T(\mathrm{tgt}\,g)$, for every product test $g$,
   with `leviTarget κ q τ ha g`, that is with
   $$\sum_a \Bigl(\prod_i q_i(a_i)\Bigr)\,
   \Theta_{\boxtimes_i \tau_{i,a_i}}(g),$$
   the external tensor characters taken with `Measure.pi κ`.
8. *Conclusion.* Substituting this identity into the identity of step 5
   proves the comparison with coefficient $u\prod_i t_i/s_M$. If
   $u\prod_i t_i = s_M$, this coefficient is $s_M/s_M = 1$ because
   $s_M \ne 0$, which proves the unit identity. Conversely, for a
   nonempty packet, the unit identity in the statement's form becomes
   the unit identity of step 5 after substituting step 7 backwards, and
   the equivalence of step 5, with the spanning result of step 2, gives
   $u\prod_i t_i = s_M$.

The scalar criterion is thus conditional on the matching, orbital and
distribution formulas assumed in the statement; the proof derives no
geometric input. The ordered positive and negative packets of
`D.E x s` enter only through step 6.

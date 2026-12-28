# Fourier densities on source height quotients

Arthur, *A stable trace formula III*, §4, Lemma 4.3(a), pp. 54–57,
uses the trace at one finite place and a compact profile away from it
in a height integral. `SourceFibre` treats a split form of this integral
in the ordinary valuation coordinates of `SourceTraceDecay`.

Let $L$ be the valuation lattice and $Q=L/H(Z)$ the quotient by the
heights of a subgroup $Z$. The admissible representation acts on $Z$
by the character $\zeta$. For an almost compact test $\phi$ with the
corresponding equivariance, `coeff_mk` identifies the coefficient
$c([l])$ with the distribution character evaluated on the compact
slice of $\phi$ at $l$. This holds for every representative by
`sourceTrace_mk`.

For an additive total height $z:Q\to E$ and a `HeightFibre` with
profile $b$ away from the distinguished place, `value` is
$$
  A(w)=\sum_{x\in Q} c(x)b(w-z(x)).
$$
`linear_lift` extends the composite $L\to Q\to E$ by prescribing its
values on the standard real basis. That basis also gives an integral
basis of $L$, so the two additive maps agree on $L$. No freeness of
$Q$ is needed. If $c$ belongs to `rapidSequences Q`, `schwartz` uses
this lift in `quotient_smooth` with the Schwartz profile of `HeightFibre`.

For a linear isometry $u:Y\to E$, `profile_schwartz` restricts a finite
sum to $F_i(y)=\sum_{j\in t} A_{ij}(uy)$ using the antilipschitz
property of $u$. Given a Levi family on the finite dimensional real
inner product space $Y$, `density` constructs a Schwartz function
$$
 d(\xi)=\int_Y e^{2\pi i\langle y,\xi\rangle}
                \sum_{i\in s} a_i F_i(y)\,dy.
$$
For every `BoundedTest` with restriction $\beta$ along this family,
`integral_heightDensity` and `LeviFamily.atZero_eq` give
$$
 \sum_{i\in s}a_i\int_Y F_i(-y)\widehat\beta(y)\,dy
 = \int_Y d(\xi)\beta(\xi)\,d\xi .
$$
If $Y$ is nontrivial, `mem_leviForms` follows by congruence with the
integral form. The decomposition into these profiles, including the
measure normalization, and rapid decrease of the coefficients are
inputs to the application to an adelic trace.

# The discrete trace from corrected packet sums by radius

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.3 (iii)–(v), pp. 1207–1208, specify the semi-finite trace.
X.5.9 (1), p. 1218, and X.8.1, p. 1241, give the endoscopic comparison.
`MWRadius` uses the radius decomposition of `HeckeRegroup` to sum an
expansion indexed by linear parameters. Its application to
[corrected packet sums](MWCounted.md) is derived here.

For a fixed test $f$, a parameter function $a$ satisfies `MWRadius` when
its restriction to $t(\psi)=s$ has finite support and sums to $A_0.L(s,f)$
for every $s\geq 0$, and the resulting sums over nonnegative radii have
sum $S.\mathrm{trace}(d,A_0.e(f))$.

`MWRadius.of_trace` proves this for any $a$ equal pointwise to the
restricted spectral traces of an aligned expansion. By the slice formula
the value at $\psi$ is the class coefficient at $c(\psi)$ and radius
$t(\psi)$. At fixed $s$, rigidity gives injectivity of $\psi\mapsto c(\psi)$
on the radius fibre. The support property of `AtParameters` makes the
regrouped coefficient zero off the image. Pull back the finite support
and the sum of `HeckeStage.grouped_of_expands` along the injection. The
total formula of the comparison then sums these values over the radii.

`MWPacketTrace.byRadius` fixes any matching family $V$ of symmetric
representatives for $f$. At every sufficiently large level there is an
active match $g$ and a unique function $\delta$ of the parameter satisfying
`LevelCorrections.Value` at that level for $V$. For every such $g$, both

$$
 a(\psi)=\sum_i \mathrm{FamilyTrace.term}(J,M,\psi,V,i)+\delta(\psi)
 \qquad\text{and}\qquad
 a(\psi)=\sum_b \mathrm{mwShellTerm}(\Phi,N,B,L,g,\psi,b)
$$

satisfy `MWRadius`. In the first formula the correction is added once
after summing over the copies. The common radius form also equals the
weighted endoscopic radius sum on $g$ by `HeckeSizeStatement` and the
spectral identity of the expansion.

For the proof, use one active match to construct $\delta$ as a difference
of sums. The correction equivalence gives pointwise uniqueness. The two
`HasSum` formulas in `MWPacketTrace` identify the corrected copy sum and
every matching shell sum with the restricted trace. Apply
`MWRadius.of_trace` twice. This order permits cancellation within each
corrected term and within each radius. No unconditional summability over
all individual copies, parameters or corrections is asserted.

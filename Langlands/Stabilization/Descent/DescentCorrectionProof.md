# Proof of the component correction at a parameter

`descentCorrection` compares the two powers of the component order in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.3.2, p. 789 and VII.5.8, pp. 827–830. The positive order
on p. 789 remains in the expansion. The proof uses the hypotheses of
`DescentCorrectionStatement`, including the geometric and arithmetic
comparisons and the local product laws for each pair and test.

## Removing the extra factor for one triple

Fix a stable parameter $x$, a normalized pair $p$ over $x$ and a test $f$.
Write $T_t$ for the distribution `L.contribution p t` and $m_t$ for
the order of the **source** chamber stabilizer of the admissible triple
$t$. The identity Weyl element fixes the source pair, so $m_t$ is nonzero.
Using the volume, covering and component data in `Covering`, `single`
applies `DescentScalarStatement` to get

$$
  m_t^{-2}T_t(f)=C |W^{\bar H}| r_2.
$$

The strict nonstandard substitution for this row gives $r_2=r_1$.
`DescentIndividual.germ_sum` then evaluates $r_1$ from the local product
laws. This gives the sum on p. 832 for the scaled term without assuming
`DescentIndividual.Factors` for the original term.

## Recovering the invariant coefficient

`DescentTriplesStatement` gives finiteness of the admissible pairs and
the decomposition of `L.refined p` by the projection to the descended
data. In `scale_sum` the sums over each fibre of triples and over local
profiles are interchanged. For each profile, `B.rows` reindexes that
fibre by the transfer indices. Linearity combines the transfer factors
into `localSum` as in VII.5.9(2), p. 833.

Write $w(p)$ for the **target** pair weight in VII.5.1(6), p. 814. The
distribution `excess L p` is

$$
  D_p=w(p)^{-1}\sum_t(1-m_t^{-2})T_t.
$$

`subtract` groups this sum by the same projection. Subtraction leaves
$w(p)^{-1}\sum_t m_t^{-2}T_t(f)$, which by `scale_sum` is the sum of
`localSum` over the descended data divided by $w(p)$.

`evaluate` transports the class and both factors of $w(p)$ to the common
coordinates and applies the rational descent inputs of VII.8, pp. 916–922.
When the class lies in the image of `chi`, the assembly and covering
statements supply the eventual sum used by `DescentFinalStatement`.
Otherwise the representative set is empty and the invariant coefficient
is zero. In this case `empty_sum` uses the profile comparisons to express
each transfer as an empty sum. In both cases the difference evaluated
on $f$ equals the invariant coefficient $A$ at $x$ evaluated on $f$.
Extensionality gives `L.refined p` equal to $A+D_p$, even though the
comparison data may depend on $f$.

## Averaging over normalized pairs

The chamber hypotheses give a finite, nonempty fibre $S$ over $x$.
Applying `average` to the refinement formula just after VII.5.1(6),
p. 814, cancels the cardinality of $S$ in the sum of the constant term.
The expansion is therefore

$$
  A+|S|^{-1}\sum_{p\in S}D_p.
$$

Since $|S|$ is nonzero in $\mathbb C$, equality with $A$ holds exactly
when $\sum_{p\in S}D_p=0$. The criterion allows cancellation between
terms and leaves the vanishing of the total correction open.

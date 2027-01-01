# Computing the coefficients of a measured ordered row

`orderedCoefficients` proves the three assertions of
[OrderedCoefficientsStatement](OrderedCoefficients.md). Write $r(x)$ for
`m.reduced x` and $\Delta(x)$ for `m.A.Δ x`. By `m.normalized`,
$r(x)=t\Delta(x)$ in $\mathbb C$, where $t$ is `m.N.twistRoot`.
For any two matching pairs $x,y$, `cancel_ratio` proves
$r(x)/r(y)=\Delta(x)/\Delta(y)$ by cross multiplication in the units
and substitution in $\mathbb C$. The ratio law then follows from
`m.A.ratio`. The adjustment assertion is associativity because
`Datum.adjust` multiplies the scalar by $a$ and leaves the prime terms
unchanged.

Fix a row $\delta$ and put $s=C.\mathrm{scale}(\delta)$. Write $d_H$
for the target square root of the absolute moving determinant at the
projected row. The unit `fibre.scale` is $s/d_H$ by target regularity.

For each source index $i$, `SourceOrbits` gives the raw weight as $s$
times `Transfer.rawFactor`. The representative belongs to the matching
locus by `classes.mem`, so `NormData.extend` evaluates to $\Delta(x_i)$
at the pair selected by `fibre`. With $d_i$ the corresponding source
square root, `Transfer.deltaIV` is $d_i/d_H$. The first clause of
`Discriminants` identifies the divisor in `Measured.coeff` with $d_i$.
The proof substitutes the normalization identity and uses `reduce_source`
with `m.X.D.discriminant_ne_zero` to obtain
$$
S.\mathrm{coeff}(i)
 = \frac{s\,t\Delta(x_i)(d_i/d_H)}{d_i}
 = \frac{s}{d_H}r(x_i).
$$

For each ordered target pair $(j,k)$, `div_mul_div_comm` combines the
two measured coefficients into a single quotient. `ProductTarget`
identifies the product of the raw weights with $s$, and the second
clause of `Discriminants` identifies the product of the divisors with
$d_H$. Thus $A.\mathrm{coeff}(j)B.\mathrm{coeff}(k)=s/d_H$.
These pointwise identities give `Fibre.Reads` even for a row with
no source indices.

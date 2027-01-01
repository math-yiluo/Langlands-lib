# A single family on the ordered geometric supports

`PacketTable.Orbital.Atlas.MeasuredRows.Incidence.OrderedPowersStatement`
computes the coefficients at the central powers in
[OrderedPartition](OrderedPartition.md) and gives its `ClassDescent`
hypothesis from unweighted geometric comparisons. It is a derived
criterion for a characteristic zero nonarchimedean local field in the
group universe. See Hiraga, *On functoriality of Zelevinski involutions*,
Theorem 5.6, pp. 1641–1642, for comparison at large powers, and Xu,
*On Mœglin’s parametrization of Arthur packets*, Appendix A, (A.2),
pp. 946–948, for the ordered Jacquet sum. The inverse pairing convention
comes from Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.2.1–2, pp. 28–33.

## The fixed data

Use the [ambient rows](AubertMeasuredRows.md) $M$ of a measured atlas at
one key and component, their `rowDatum` normalization, a cut $p$, and
[full Levi charts](AubertMeasuredLevis.md) $L_t$ indexed by Weyl
occurrences. The geometric lines and the [incidence](OrderedIncidence.md)
$S$ are independent of the coefficients. The ambient lift of $\delta$
is `M.lift δ`, once for every power and label. At
$j\in S(t,n,\delta)$ the Levi lift is `S.lower t n δ j`. `atRow`
transports the rational pair coordinates along the given equalities of
packet rows. It does not require injectivity of the row maps.
`MeasuredAt` requires the [discriminant identifications](OrderedCoefficients.md)
for the given presentations at the chosen lifts, including the product
of the two target multipliers. The same presentations and quotient
measures enter the geometric comparisons and the weighted result.

`Coordinates.based` uses the same [construction of the Levi entry](OrderedRowComparison.md)
as for common restriction, with the relation `Along` for each line. The
single calibration is imposed before weighting the full Levi chart. In
particular no new unit is chosen for the powers. `Coordinates.step` uses
the actual central shifts $z_t,w_t$ of that line. For every Levi pair
it requires a matching pair shifted once by $z_t,w_t$ and the
[cocharacter comparison](LocalPrincipalFactorLine.md) for these two
pairs. Its root data display both sets of terms. Its geometric class
is induced by a split scalar up to a boundary, and the adjoint map
restricts its Weil cycle to the given parameter. Fix one such scalar and
parameter per label. `character` is the inverse pairing at that scalar,
denoted by $\chi_t$. This is the multiplier from the original Levi value
to the translated Levi value. No character evaluation is an assumption
on the ratio of the two absolute factors.

## The two comparisons

Let $k_G,k_L$ be the class scales divided by the respective target moving
multipliers at these lifts. `weights` uses `Incidence.coefficients` to
set
$$c(t,n,\delta)(j)=k_G/k_L\quad(j\in S(t,n,\delta))$$
and zero elsewhere. The quotient is a unit on every supported label,
so the finite support is exactly $S(t,n,\delta)$. This is the reciprocal
of the restriction ratio when evaluated at the same lifts.

* `SourceMap` gives the active bijection over the sum of all Weyl
  occurrences and supported labels, the measured orbit relation, and
  `Line.Related` for the actual rational representatives. The latter
  gives a shifted Levi match at the specified power with a rational
  source conjugacy and geometric target conjugacy after inclusion.
  Then `SourcePartition` holds with ambient coefficient
  $\chi_t^n c(t,n,\delta)(j)$ times the original Levi coefficient.
  In the language of `ClassList.Factors` this follows at every active
  occurrence by `ClassList.Factors.scale` and `leviBifactor`.
* `TargetMap` gives the active joint bijection and the two measured
  relations at fixed $t$. The ambient product coefficient is
  $c(t,n,\delta)(j)$ times the Levi product coefficient, with the
  positive factor first. This is `TargetPartition` on exactly the same
  support and uses the same lifts.

An empty support gives the zero vector. A supported piece may have no
active source terms. In that case no base occurrence is needed there.
`Geometry` requires the unweighted comparisons at the levels, translates
and strict cosets used by `ClassDescent`. The theorem keeps these choices
and supplies the weights and character. It does not prove the geometric
partitions, existence of the pinning or cocharacter data, or an
endoscopic character identity.

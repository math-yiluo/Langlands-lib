# Local transfer data and a common power chart

This is a change of coordinates for the comparison of logarithmic
coefficients in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.8, pp. 292–294 and III.7.1, pp. 393–399. It combines
the support description of distributions with the use of a common
denominator in II.3.3–4, pp. 282–285. It is an intermediate statement
derived for the split coordinates of `CentralChart`.

Fix the local Levi datum `e`, one stable parameter `c` and the family
`A` of ambient transfers. `SourceParameters` describes the prescribed
semisimple support $O$ by finitely many values of a Jordan parameter.
`LocalPull` uses the regular rows of `e` to express proximity of the
matching supports and detection on the stable side. It supplies the
identification of the split components by an integral matrix and the
corresponding pullback of germs. `LocalCoefficient.row` constructs the
II.3.8 sum data using the actual ambient entries, the source constant
term and the auxiliary restrictions for the same descent laws. The
primed root sets, their class and germ inclusions, and the smaller stable
coefficients are inputs.

The transfer square is required on tests modulo the sum of the local
vanishing space and the stable kernel. The Levi and ambient rows have
separate matching data. In applying I.3.3, p. 60, one can use forward
compatibility on geometric semisimple classes for support. Inclusion of
matching pairs and restriction of factors require ambient strong
regularity. No converse about a normalizer is used. Relevance and the
geometric justification of the square must be established separately.

`LocalCoefficientStatement` identifies the two distribution fibres with
the corresponding local duals. For $N>0$ it asks for a single germ
automorphism $g$ given by $f(a)\mapsto f(a^N)$ and, for every lattice
$J$, a linear equivalence from the ambient tensor in `EndoscopicRow` to
`ChartValue`. The latter has logarithmic factor $U_J$ and distribution
factor the quotient of `sourceOver M O` by the annihilator of the source
constant term. Testing the transported tensor against any ambient test
must give $g$ of the original tested germ. Thus a comparison of tensors
can be tested on the common power chart without a choice of distribution
representatives. The comparison itself is a further assertion.

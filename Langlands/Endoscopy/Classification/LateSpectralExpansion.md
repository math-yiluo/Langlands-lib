# The ordinary discrete expansion on joint tests

`LateSpectralExpansionStatement` connects the fixed-field packet identity
in `FixedStage` to the discrete realization in `LocalSystem.EarlierInput`.
The motivation is the comparison of the ordinary discrete and endoscopic
expansions on product tests in Arthur §7.4 and Mok §8.4.

`FixedStage.PlaceData` supplements the fixed-field stage with three
conditions. The outside coordinate is trivial on every variable place
group. At each place choose the connected convention or a reflection
for an index-two identity subgroup. At each shifted component \(y\)
the distinguished distribution is a fixed complex multiple of the
packet character evaluated at the localization of \(y\). This last
condition allows outside factors depending on the component. The
matching at zero and the comparison including its common positive
scale are still required by `FixedStage`.

`FixedStage.Expansion` uses the isotypic classes in the specified Hecke
fibre as its index set. On the chosen copy of class \(j\), the trace on
the averaged tests is \(b_j\) times the product of full characters for
occurrences in that copy, with \(b_j\geq0\). On the original tests the
joint trace is the sum of these products with weights
\(m_j b_j\), where \(m_j\) is `HeckeDiscrete.mult`. The assertion is
pointwise `HasSum`, without a global finiteness condition on the classes.

The second clause assumes this geometric and packet input at each key
in `GlobalCase`, together with ECR2 there. It yields `EarlierInput` with
the same fibre for the earlier comparison and the finite nonnegative
discrete realization. The statement assumes the fixed-field comparison.
It does not construct the globalizations or the matched tests.

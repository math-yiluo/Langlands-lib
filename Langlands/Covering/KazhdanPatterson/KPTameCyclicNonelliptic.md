# Nonelliptic induction for cyclic unit transfer

`KPTameCyclicNonelliptic F` is the nonelliptic step of induction on the source
rank for the cyclic unit identity. It uses the extension and basis hypotheses of
`KPTameCyclicUnit`. In particular, some base-field element maps to a uniformizer
in the extension, the norm subgroup is the kernel of the character, and the
chosen generator acts cyclically. Write $d=[E:F]$.

Suppose that in every positive rank $k<m$ the two integral subgroup indicators
satisfy `KappaMatchAt` at all elements with regular semisimple restriction to
$F$. This hypothesis ranges over all eigenunits of sign $(-1)^{k(d-1)}$ and
all Haar measures giving the respective integral subgroups volume one. Then the
same identity holds in rank $m$ with sign $(-1)^{m(d-1)}$ whenever the
restriction is regular semisimple and the source element is not regular
elliptic. There is no integrality condition on the element and no rank bound
in terms of the residue characteristic.

## Proof

`kpTameCyclicNonelliptic` realizes the fields as finite extensions of the same
$p$-adic field using the compatible valuations and the module topology. Uniqueness
of the topological data allows use of the canonical models. The relative order
formula applied to the specified uniformizer gives the reverse inequality to
monotonicity of the absolute ramification indices, hence equality.

`unitRank` identifies matching at a specified target rank with matching for
all normalized Haar measures by substituting the rank equality and using Haar
uniqueness. `unitRankSpherical` then identifies the spherical Hecke units with
the integral subgroup indicators.

In `padicStep`, regularity after restriction implies regularity over $E$. As in
`CyclicInductionEllipticReduction`, conjugate the nonelliptic source element
into a proper two-block Levi. Restriction takes it to the corresponding Levi
with ranks multiplied by $d$, so both smaller restrictions are regular
semisimple. Choose eigenunits for those two ranks and use the induction
hypothesis on the blocks. `kpCyclicTwoBlockUnit` combines exactly these two
unit identities. Finally, conjugation invariance returns the matching identity
at the original element. The numerical tameness, roots of unity and integral
basis assumptions are retained for compatibility with `KPTameCyclicUnit` and
are unnecessary in this step.

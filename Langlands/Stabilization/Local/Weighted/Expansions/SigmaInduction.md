# Isolating the identity summand in stable induction

The lemma in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.11, p. 299 refers to the argument of II.1.14(ii),
pp. 234–239. `SigmaInductionStatement` is the deduction for the tensor
coefficients once the descent data and the smaller stable identities are
available. Write $P$ for induction and $P_L$ for the map it induces on
induction quotients. The resulting identity is

$$
  \sigma^G_J(P\delta) = \sum_L e_R^G(M,L)
     \sum_{rJ'=J}(R_L\otimes P_L)\sigma^L_{J'}(\delta).
$$

Here $r$ restricts characters and $R_L$ restricts logarithmic germs.
The inner sum runs over the lower classes, with at most one lift. All
lattices use numerator coordinates for one positive denominator of the
scaled roots. Equality is in the tensor product of the ambient germ space
with the ordinary induction quotient. This is the quotient in which the
stable coefficient is defined by subtraction.

`StableRow.entry` puts the stable coefficient at `none`. The entries at
`some i` are the projections of smaller coefficients with zero on missing
classes. `SigmaDiagram` identifies the ellipticity conditions and the
matrix center indices with the corresponding data of `DescentDiagram`.
Both relative Levi indices are one. The identity projects to the identity
in every lower row. Its $e$ is $d_R^G(M,L)$ divided by the index of the
fixed ambient dual center in the intersection of the fixed Levi centers
when the split spaces are complementary, and zero otherwise.

The hypotheses include the geometric inputs of `OrbitRows`, a stable
input inducing to the specified upper stable input, and the individual
stable induction identities after projection for each nonidentity
elliptic parameter. `DescentDiagram.terms` uses only elliptic projected
parameters in these identities. The identity parameter is excluded from
these premises. Verification of the diagram and the smaller identities
in the simultaneous induction for triplets is a separate step.

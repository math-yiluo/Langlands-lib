# Transfer and volume in a single descent row

The two evaluations used in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.16, pp. 915–916, refer to the
same homogeneous parameter group. `DescentEvaluatedStatement` gives
both inputs of `DescentUniform` for one row. It combines VII.6.9–10,
pp. 857–871, VII.7.1–2, pp. 871–873, and VII.7.10–15, pp. 900–915.

`Realized` requires the stabilizer group of the row to be a topological
group. It identifies the indices of the transfer sum with a presented
parameter fibre and the parameter group with its homogeneous subgroup.
The presentation of the fibre, the duality and exactness hypotheses,
the recovery of rational classes, the local comparisons and the
arithmetic data at the lifts are inputs. The three maps used for
recovery also occur in `DescentMass.Inputs`. The local comparisons
in `Transfers` require both a parameter and a rational lift. The two
character identifications are required for all sufficiently large
auxiliary sets of places.

Under these hypotheses and the indicated intermediate statements,
the row's transfer equals the double average multiplied by the order
of the parameter group divided by the number of lifts, for every
sufficiently large auxiliary set. At every lift the ratio is given by
VII.7.10, the local scalar equals the reciprocal component index and
the connected Tamagawa number is nonzero. The row weight is eventually
the character of the product of the two representatives, as in VII.8.1.

The sum of transfer factors is zero if the lift set is empty. A
nonzero double average at any auxiliary set forces equality of the
two characters on the stabilizer group and existence of a parameter.
The first evaluation uses division in the field of complex numbers,
where division by zero gives zero. The vanishing in the empty case
therefore has independent mathematical content.

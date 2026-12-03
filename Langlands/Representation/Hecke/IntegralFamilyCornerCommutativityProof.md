# Commutativity of the Hecke corners of an integral family

`Langlands.Hecke.integralFamilyCornerCommutativity` proves
`Langlands.Hecke.IntegralFamilyCornerCommutativityStatement.{uF}`. For the compact open
subgroups of the given integral family and the specified Haar measures, the Hecke corners
are commutative at all but finitely many finite places. [Statement](IntegralFamilyCornerCommutativityStatement.md)

The Lean proof applies `IntegralFamilyCorner.integralFamilyCornerCommutativity_of_hyperspecial`
to `Langlands.Hecke.hyperspecialCornerCommutativity`, both at universe `uF`. The reduction uses
adelic gluing to identify the given family with the integral points of a good model at almost
every finite place. At those places the canonical model over the valuation ring has connected
reductive special fibre. The comparison of rational points with local coefficient points
transports commutativity for the pulled-back Haar measure to commutativity for the given
measure on the local point group. [Adelic reduction](IntegralFamilyCornerCommutativityReduction.md)

The local input is Getz–Hahn, *An Introduction to Automorphic Representations* (2024),
Theorem 5.5.2 (printed p. 147, PDF p. 162). Its Lean proof uses the Cartan covering and
Gelfand's argument. [Hyperspecial proof](HyperspecialCornerCommutativityProof.md)

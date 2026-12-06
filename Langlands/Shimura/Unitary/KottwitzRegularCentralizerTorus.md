# Finite étale unit groups as quasi-split models

`isTorus_weilGm_of_etale` identifies the unit group of a finite
étale field algebra, regarded as a group scheme, as a torus. After
base change to the algebraic closure, the algebra is the product
of copies of the closure indexed by its geometric prime spectrum.
The base change and split isomorphisms for the unit group identify
it with the corresponding product of multiplicative groups.

`isQuasiSplit_of_commutative` uses a connected reductive
commutative group itself as its Borel. The identity defines a
maximal connected solvable subgroup, with the same argument
after base change to the algebraic closure.
`QuasiSplitCentralizer.ofGroup` then packages a quasi-split group
with the quotient by its full centre and the descended conjugation
action from `adjointQuotientExistence`.

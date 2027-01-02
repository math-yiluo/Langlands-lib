# Extension and finiteness above an open subgroup

`induce h M` uses `Langlands.Induction.smoothCompactInduction` from
`Induction.OpenAdjunction`, viewing the lower subgroup inside the upper
one by `Subgroup.subgroupOfEquivOfLe`. For an open lower subgroup,
`induction_unit` gives an injection into the restriction. Evaluation at the
identity proves injectivity. `cosetSum_comp_unitMap` extends any morphism
from the inducing representation to a restriction across this unit.

For a compact upper group of invertible pro-order, `Sel.exists_up` applies
`LocalCenter.separate` to the image of a nonzero vector. This proves
existence of an upper simple whose restriction contains the lower simple.

`finite_detect` bounds up to isomorphism the simple targets of morphisms
that are nonzero on a given vector. Vectors having this property form a
submodule by finite union. They include every simple copy by Schur's lemma,
so `Components.test` proves the claim on every smooth module. Fix a single
nonzero vector in a lower simple. Every occurrence map out of that simple is
injective, so the corresponding extended map detects the image of this same
vector in compact induction. This proves `finite_above`. A finite union
over simple representatives gives `Sel.Finite.up`. The bound concerns the
number of classes and imposes no restriction on their multiplicities.

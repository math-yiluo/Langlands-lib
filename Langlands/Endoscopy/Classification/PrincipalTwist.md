# Determinant twists of principal GL extensions

`PrincipalData.TwistTransport` describes how to compare the principal GL test spaces at two keys. It is an internal reduction for the ordered factors of [the parameter split](../ECR/Split.md), where each side uses a prescribed twist. In particular the positive side at the zero representative uses the full block multiset and its own character $\eta$.

Let $L,Q$ denote the principal data. The inputs include a matrix chart on the first group, a character $\eta$ of the units in the catalogue, a Haar preserving topological group isomorphism $d$ from the first group to the second, and an equivalence $E$ of $L$'s representation twisted by $\chi=\eta\circ\det$ with the pullback of $Q$'s representation. The isomorphism must respect the twisting automorphisms and $\chi$ must be invariant under the first automorphism. The normalization test requires a vector $v$ and linear functional $\ell$ such that

$$\ell(A_Q E v)=\ell(E A_L v)\ne 0,$$

where the $A$'s are the actual extension operators.

`conjugate_extension` proves the operator identity from this test in the general setting of equivalent admissible irreducible representations. The ratio $A_L^{-1} E^{-1} A_Q E$ commutes with the first action. `admissibleSchur_scalarEndomorphism` makes it scalar and the test forces that scalar to be one. `TwistTransport.extension` applies the lemma to the twisted model. Admissibility comes from pullback and equivalence, irreducibility from `isIrreducible_twist_iff`, and the two intertwining equations from the stated compatibilities.

`TwistTransport.character_eq` gives $\Theta_Q(f)=\Theta_L((f\circ d)\chi)$ for every Schwartz–Bruhat test. It changes group coordinates by `twistedDistribution_pullback_groupIso`, moves the extension across the equivalence by `twistedDistribution_eq_of_equivalent` and then uses `twistedDistribution_twist_eq_weight`. These are the extended GL characters defined in [PrincipalCycle](PrincipalCycle.md). The result assumes the representation equivalence and the normalization test. It establishes neither of these from parameter data and assumes no packet identity or unitarity.

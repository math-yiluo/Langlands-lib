# The degree-one adelic cokernel

Write $C_i$ for the quotient of the adelic hypercohomology group
`LevelFirst.adelicH` by the image of the continuous global crossed
homomorphisms (`LevelFirst.compare`). The quotient has projection `projC`.
The transition on adelic classes sends the global image into the global image,
so it descends to `downC`. The identities for composition and identity maps
follow on representatives from the corresponding identities for the two tori.

The two arithmetic assertions in `CokernelArithmeticStatement` isolate inputs
in the argument of Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, §3.5, Lemma 3.5.3.

* `CokernelCompactnessStatement` asks for compact Hausdorff group topologies
  on all the $C_i$ with continuous transition maps. The topology on each
  cokernel is existentially quantified. In particular no assertion is made
  that a discrete cochain topology induces such a topology on the cokernel.
* `CokernelDetectionStatement` asks that for each $x\ne 1$ in $C_i$ there
  be a continuous character-module cocycle $z:\Gamma\to M_i$ such that,
  whenever $x$ lifts to $C_j$ for $j\ge i$, the inflation of $z$ to $M_j$
  is nonprincipal. This is the consequence of a separating pairing with
  $H^1(F,M_i)$ that the limit argument uses. Indeed a character pairing
  nontrivially with $x$ would, by naturality, still pair nontrivially after
  inflation with every lift of $x$.

This module states both inputs. It proves the vanishing of the ordinary
inverse limit assuming detection. Given a nonidentity class, apply
`exists_character_coboundary` to its detecting cocycle. At the resulting
index $j$ inflation is principal, so the class cannot lift from $C_j$
(`exists_not_liftable`). A compatible sequence on a tower lifts each of
its terms to every refinement, by taking a tower stage above both indices
and composing transitions. Hence every term is trivial (`compatible_eq_one`).
Only exhaustiveness of the tower is needed here.

# Noncompact parameters in the translated rows

Waldspurger, *Le lemme fondamental pondéré tordu*, §5.1(1), p. 147,
uses compactness of matching classes to exclude a noncompact parameter
from the support of the transferred unit. Section 6.1, p. 158, treats
the two sides of the identity. For the distribution formulation in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2–4, pp. 301–304, the ordinary contributions on the
endoscopic side involve auxiliary central translations. This module
gives sufficient geometric data for the exclusion at **every** translate,
before integration against the central character.

`CompactOrigin` realizes an ordinary twisted space in a topological
overgroup, with compact base point. Here a compact element has cyclic
subgroup with compact closure. `CompactOrigin.of_mem` uses the twisted
unit at that base point and conjugation invariance to show that a
representative meeting the unit up to conjugation is compact. A continuous
homomorphism preserves compact elements when its target is Hausdorff,
since the compact image of the cyclic closure contains the new cyclic
closure. A closed embedding reflects compactness by taking the inverse
image of the latter closure.

`AuxiliaryArgument.Projection` specifies a continuous homomorphism
from the auxiliary overgroup to an endoscopic group of points, together
with a closed embedding of the parameter group into that same group.
It assigns a projected conjugacy class to each auxiliary invariant.
Central translation leaves this assignment unchanged. At the matched
base invariant its value is the class of the embedded parameter.
The data also supply ordinary unit evaluations on translates of the
original row, identifying the projected class of each representative.

`AuxiliaryRows.translated_preimage` evaluates the sum of singletons at a
surviving index. If the index had no preimage, every term would vanish.
`translated_class` then uses matching and equivariance to compute the
invariant. Thus an intersection with the unit would give a compact point
whose projection is conjugate to the embedded parameter. Reflection
through the Levi embedding contradicts noncompactness. This proves
`Projection.misses` even when several terms have the same translated index.

`RegularGeometry.of_noncompact` combines this argument at each node of the
stable recursion with the compactness implication for the main matching
diagrams. It gets each diagram from `InducedRegular.diagrams` and constructs
the `excluded` case. The diagram implication, the realizations and the
projection data are hypotheses. No choice of a contributing central coset
or Lie algebra identity is needed in this case.

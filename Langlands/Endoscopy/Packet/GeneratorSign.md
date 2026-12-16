# The correction character on individual occurrences

This module proves the finite weight calculation for the generator formula in AGIKMS, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Corollary 4.4.5. For a family of weight strings of lengths $a_i$ on which duality acts by reversal, `middleMultiplicity` counts occurrences of a class among the middle positions of the odd strings. Suppose the assigned classes $\rho_i$ are fixed by duality, they give the middle entries when $a_i$ is odd, and equal assigned classes have lengths of equal parity. Assume also that occurrence equivalence implies equality of the constituent multisets, for the correction to be defined on the full quotient.

For the coordinate generator $e_i$, `GoodFamily.overlapCharacter_generator` gives

$$\chi(e_i)=\begin{cases}1& a_i\text{ even},\\-(-1)^m & a_i\text{ odd},\end{cases}\qquad m=\#\{j:\rho_j=\rho_i\}.$$

The even case follows from pair cancellation. In the odd case the overlap weight reduces to that of the singleton middle class. This class occurs in the total multiset, so its weight is one exactly when its total count is even. At a fixed class the lower and upper halves of each string contribute equally. Thus the total count modulo two is the middle multiplicity modulo two. The parity assumption identifies that middle multiplicity with $m$ when $a_i$ is odd.

`GoodFamily.coTemperedPacket_arthurElement` also proves that the corrected pairing at the vector of even lengths agrees with the original pairing at that vector. It uses the vanishing of the overlap form there and requires no assignment of the $\rho_i$. This is the distinguished-element sign calculation of §5.1. Realizing the weight strings and establishing the original pairing value in Proposition 5.1.2 are separate issues.

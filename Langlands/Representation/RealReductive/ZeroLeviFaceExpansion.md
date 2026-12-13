# Face expansion on the zero Levi

`StandardFace.exists_zeroLeviFaceExpansion` gives an expansion for arbitrary
compact factors and zero Levi parameter. Its exponents lie among the
restrictions of chamber exponents. At a split parameter $m=\exp T$, if
$H+T$ belongs to the open minimal chamber (with the face inclusion implicit),
the term at $H$ is the sum of the corresponding restriction fiber evaluated
at $H+T$.

First choose a split representative for each triple of parameters. When
$m=\exp T$ for some offset whose translate meets the open chamber, take $T$
itself and retain the compact factors. The split coordinate recovers $T$
uniquely, and the complementary simple roots are strictly positive there
since they vanish on the face. This choice lets the exact fiber identity for
split translates apply simultaneously at all required arguments.

Otherwise, take a closed Cartan decomposition of $m$ in the zero Levi.
The complementary simple roots lift from positive roots of the zero Levi,
so they are nonnegative on the included Cartan point. Absorb the compact
factors into the two original ones, using commutation with the face split
exponential on the left. The split-translate expansion therefore applies
in both cases. `CoefficientExpansion.ofPointwise` assembles these families
using their common chamber degree bound.

The auxiliary lemma `exists_zeroLevi_of_splitProj_eq_zero` realizes a minimal
split offset in the kernel of the face projection as a zero Levi exponential.
These arguments apply the split-coordinate expansion to the group variables
of Casselman and Miličić (1982), §6.

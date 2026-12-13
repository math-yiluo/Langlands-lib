# The translation round trip on local regular trace densities

Fix a Cartan and write $W$ for its complex Weyl group. Given a family of
shifts $s_i$, `cartanShiftCharacters` assigns to $(w,i)$ the infinitesimal
character of $s_i(w\Lambda)$. The shifts may depend on the input weight.

`exists_primaryDerivative_of_cartanShifts` applies
`IsAdmissibleHilbertTensoringImage.exists_primaryDerivative` to this family
on a connected group with full slice and trivial Lie split component.
The admissible starting representation has finitely generated
Harish-Chandra module, a compact multiplicity bound and smooth local
character germs. For prescribed local regular trace densities of the
representation and its translation, the lemma supplies a central element
whose primary polynomial of order $|W|$ gives the translated density by
local differentiation. The element itself evaluates to one on the target
orbit and zero on all other comparison parameters. Indeed,
`cartanSliceParameterCharacter_eq_iff` tests equality by orbit membership,
and if $t\alpha=\Lambda$ then the family includes the shifts at
$\alpha=t^{-1}\Lambda$.

`localRegularTraceDensity_roundTrip` concerns successive admissible Hilbert
tensoring images from $\Lambda_0$ to $\Lambda_1$ and back. It assumes inner
type, the initial regular eigenfunction germs and local regular trace
densities for all three representations with common measure and split
character. At a regular element $g$ fixing the Cartan pointwise, it assumes
the Cartan basis data, a free orbit at $\Lambda_1$, a unique wall shift,
and paired finite trace expansions with reciprocal coefficients on the
matching weights. Then

$$\Theta''(g)=|\operatorname{Stab}_W(\Lambda_0)|\,\Theta(g).$$

Restrict the initial eigenfunction germs to the open regular set. Use the
first projector with shifts $\alpha-\mu_i$, then take its local derivatives
as smooth representatives for the intermediate trace density. Finite
generation and the compact multiplicity bound pass to the first image.
Use the second projector with shifts $\alpha-\mu_i+\mu_j$ on the same
initial orbit. Conjugation invariance of the intermediate density follows
from `localRegularTraceDensity_conj`. The result now follows from
`localTensorCharacterDerivative_roundTrip`. This is a pointwise formula
and assumes the finite trace data at the chosen element.

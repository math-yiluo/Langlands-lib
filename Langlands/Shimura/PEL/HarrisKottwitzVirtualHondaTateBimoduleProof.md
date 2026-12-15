# Realizing the regular bimodule on a virtual power

`virtualBimodule` proves `VirtualBimoduleStatement`. This implements the
unpolarized part of the regular construction in Kottwitz (1992),
pp. 438–439.

Give $A$ the $M$-vector space structure from right multiplication through
$j$. In a basis of this space `virtualRegularAction` gives left multiplication
matrices with entries acting on the single factor through $\rho$. The right
field action is diagonal. Transport these matrices through the endomorphism
algebra equivalence of `virtualAmplification`. Its formula for Frobenius
identifies the diagonal action of $g$ with the new Frobenius. A diagonal entry
detects the field action since the basis is nonempty. The equivalence also
transports the joint centralizer computation.

After extension to the away adeles, `rightCoordinates` computes the basis
expansion of both products on pure tensors and extends by additivity.
`tateCoordinates` uses projections and inclusions of the power to identify
its Tate module with the tuple of Tate modules of the factor. The action of
a rational endomorphism then becomes matrix multiplication by its Tate
entries. Applying `virtualSingleFrame` to each coordinate between these two
identifications yields the required frame. Finally `dimensionOfFrame`
compares ranks through the geometric adelic rank theorem, using a place away
from the residue characteristic to ensure the adelic ring is nontrivial.

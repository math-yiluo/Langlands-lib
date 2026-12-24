# Descent and twisting of the signed orbit product

`Langlands.Endoscopy.Cover.admissibleCharacter` proves
`AdmissibleCharacterStatement` from `Langlands.Endoscopy.Cover.AdmissibleCharacter`.
The formulas are those of Kaletha, *On L-embeddings and double covers of
tori over local fields* (2026), §3.2, Definition 3.2.1 and Fact 3.2.2,
pp. 1240–1241, in the signed presentation of §3.1, Remark 3.1.3.

The proof first tests a lift over the identity. At an asymmetric index
the coordinate is $1$. At a symmetric index the equation
$x/\sigma(x)=1$ shows that the reversing automorphism fixes $x$. Each
other automorphism exchanging the indices differs from this one by an
element of the stabilizer. Thus $x$ lies in the pair field. On these
vertical coordinates the product for $\chi$-data is the product of
quadratic norm signs, and the product for $\zeta$-data is $1$.

`orbitHom` packages the orbit product as a homomorphism. Each coordinate
of a lift lies in the appropriate field, so continuity on the field units
suffices for continuity of the finite product. Multiplying the product for
$\chi$-data by the free sign kills every generating relation and hence
the subgroup they generate. The quotient topology gives a continuous
character. Its restriction to the sign group is the standard inclusion
because the orbit product at the identity is $1$. This argument also works
for an empty signed set.

The product for $\zeta$-data descends through `forgetLift` since its kernel
contains the kernel of that map. `CoverDatum.isOpenQuotientMap_forgetLift`
from `Langlands.Endoscopy.Cover.LiftSection` supplies surjectivity and the
quotient topology. In each construction, surjectivity of the respective
projection gives uniqueness.

Taking a pointwise quotient of two families of $\chi$-data cancels their
quadratic restrictions. Multiplying by $\zeta$-data leaves those
restrictions unchanged. The remaining character identities and
continuity follow pointwise. On a representative of an arbitrary cover
element the orbit product for $\chi\zeta$ factors into the product for
$\chi$ and the ordinary character evaluated at the projected point,
giving the stated twist.

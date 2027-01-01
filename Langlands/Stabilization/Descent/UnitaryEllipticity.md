# The singular elliptic parameter of the unitary identity

The criterion in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.1.1, pp. 749–751 compares two connected fixed
centres. VII.1.2, p. 756, (4)–(5) relates it to ellipticity on the rational
side. The rational chart already retains ellipticity of the identity.
Here the calculation is on the parameter side of that comparison.

## Cocharacters

`UnitaryCocharactersStatement` asks for a realization of `Cocharacters`
for every diagonal frame and its supplied `PrenormParameters.Model`.
The coordinates of `Diagonal.inFixedCoordinates` are exponents on
$\operatorname{diag}(t,u,u^{-1},t^{-1})$. For $t=z^i$ and $u=z^j$ the
two products of the diagonal entries give
\[
  \operatorname{powers}(i,j,z)=(z^{i+j},z^{i-j}).
\]
The integer matrix on exponents has determinant $-2$, so the map is an
isomorphism on rational cocharacter spaces. The definition tests the
linear Weyl action against the actual action on these products for every
$z\in\overline{\mathbb Q}^{\times}$. It also tests the linear root forms
against the absolute characters on the fixed torus itself. Thus a root
restricting to $t/u$ has value $i-j$ on this vector, even though its
orbit norm on the image of the vector has exponent $2(i-j)$. The pinned
linear Galois action on the fixed cocharacters is trivial. The central
translation belongs to the contracted point, and the Weyl correction
enters the Galois action on the group of the pair. Existence includes
the reflection and generation conditions of `Cocharacters`.

## The class and its chamber

`UnitaryEllipticityStatement` takes the transporter with matrix $g$ and
the positive readout of `UnitaryActionStatement`. It works for every
comparison of pairs and chambers in `ParameterPairs` and `ParameterChambers`.
Under `Comparison.phi_mk` the class of $q$ here is the image of the positive
class of that same readout. The normalized chamber condition uses the
induced Borel. The fix set of VII.5.1 (4) also requires intertwining the
cocycle. Already preserving the chamber while fixing $\mu$ leaves just
the identity by the calculation in `UnitaryWeylStatement`.

The selected roots include $t/u$ and $tu$. Singularity is expressed by
an active root and a connected Weyl group of order four, a proper subgroup
of the eight signed permutations. It contains simultaneous inversion,
which acts by $-1$ on both rational cocharacters. Hence both fixed spaces
are zero. The ellipticity conclusion in `ParameterEllipticity` concerns
all representatives of the class.

Finally a central origin has equal product coordinates, since the central
matrices are scalar. The signed permutations take $(-1,1)$ only to itself
or $(1,-1)$. Neither has equal coordinates. This excludes the entire class
from `centralClasses`, hence from the global exceptional locus of VII.3.3,
p. 790, regardless of the particular-triplet condition. No assertion on
local exceptional loci or on transfer follows here.

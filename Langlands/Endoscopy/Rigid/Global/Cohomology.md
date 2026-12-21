# Global rigid cohomology

The definitions in `Langlands.Endoscopy.Rigid.Global` follow T. Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.6 pp. 41–42, especially the construction before (3.18).

## Extension and coefficients

Fix a number field $F$ and the embeddings of closures `ι`. A `PExtension ι`
is a profinite extension

$$1\longrightarrow P_{\dot V}(\bar F)\longrightarrow E
  \longrightarrow \Gamma_F\longrightarrow 1$$

with conjugation inducing the [geometric Galois action](Band.md).
The two maps are continuous. Compactness and Hausdorffness identify
the kernel topologically with the band and the quotient with $\Gamma_F$.
The construction applies to a representative of any extension class,
including the one specified in Definition 3.5.4. The structure itself
imposes no condition selecting the canonical class.

The coefficient group `G` models $G(\bar F)$ with its Galois action,
and `Z` models the points of a finite central subgroup defined over $F$.
The action on `G` is pulled back along the projection of $E$. As in the
[local construction](../Cohomology.md), the group operations make sense
more generally. Finiteness and Galois stability of `Z` need no hypotheses
for defining the quotient, and centrality is used explicitly for the
restriction map.

## Cocycles and classes

`RigidCocycle E G Z` consists of locally constant functions satisfying
$z(ee')=z(e)\,\bar e(z(e'))$ whose values on the band lie in `Z`.
Here $\bar e$ denotes the image in $\Gamma_F$. This is continuity for
discrete coefficients. `RigidH1 E G Z` is the quotient by
$z'(e)=a^{-1}z(e)\bar e(a)$ with $a\in G$. Restricting the ordinary
cohomology relation realizes the subset description of §3.6. The constant
cocycle one defines the distinguished class.

`restrictCocycle` is a homomorphism because the band acts trivially on
coefficients. Its [finite factorization](FiniteFactorization.md) follows
from continuity. For central `Z`, evaluate a cocycle on
$e x=(\bar e\cdot x)e$ for a band element $x$. Commuting the central value
past $z(e)$ and cancelling gives Galois equivariance. Centrality also
cancels the change by $a$ on the band, so `restriction` descends to
classes. `InvariantHom.factor` uses surjectivity of the finite projection
to show that the factor still takes values in `Z` and is equivariant.

`inflation` pulls a locally constant representative back along the
projection, with trivial restriction to the band. `inflation_eq` verifies
independence of that representative. These are the first two maps of
(3.18). `mapRigidCocycle` and `RigidH1.map` apply an equivariant
homomorphism of coefficient pairs. The latter is well defined because
the change of representative by $a$ maps to the change by its image.

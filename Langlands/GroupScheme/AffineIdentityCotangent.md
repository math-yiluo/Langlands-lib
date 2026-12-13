# The cotangent space at the identity of an affine group

`Langlands.GroupScheme.AffineIdentityComparison.affineIdentityCotangent`
proves `AffineIdentityCotangentStatement`. Write $A_G$ for the coordinate
Hopf algebra of an affine commutative group scheme $G$ over a field $k$,
$I_G$ for the kernel of its counit and $e_G$ for its identity section.
The proof constructs a family of $k$-linear equivalences

$$
  I_G/I_G^2 \simeq \Gamma(\operatorname{Spec} k,e_G^*\Omega^1_{G/k}).
$$

For every homomorphism $G\to H$, the equivalences intertwine pullback
from $H$ to $G$ on both sides. The construction also applies to finite
non-smooth groups in positive characteristic.

## Proof

First let $A$ be an augmented $R$-algebra with augmentation $\epsilon$
and let $I=\ker\epsilon$. In `fibreEquiv`, the equivalence
`Algebra.AugmentationCotangent.cotangentEquivTensor` identifies $I/I^2$
with $R\otimes_{A,\epsilon}\Omega^1_{A/R}$. To pass to sections,
`fibreIso` uses the global sections isomorphism for the sheaf associated
to the module of Kähler differentials, extends scalars along $\epsilon$,
and applies `affineScalarSectionsIso`. It then pulls back the isomorphism
`relativeDifferentialsSpecMap` along $\operatorname{Spec}\epsilon$ and
takes global sections. Here scalars act through the canonical map
$R\to\Gamma(\operatorname{Spec}R,\mathcal O)$.

The key calculation in `fibreEquiv_class` follows $[x]$ through these maps.
The tensor $1\otimes dx$ gives the pullback of the relative differential
of the global function corresponding to $x$. This follows from the formula
for affine scalar extension on pure tensors and the formula for the
adjoint of `relativeDifferentialsSpecMap` on $dx$.

For a group scheme, `atOne` takes a global function to the pullback of
its differential along the identity. The lemma `atOne_map` shows that
`cotangentMap` sends this section to the corresponding section for the
pulled-back function. It uses preservation of the identity, the composition
law for pullback of sections and the adjoint formula for the map on
relative differentials.

On a Hopf spectrum the identity section is induced by the counit. A Hopf
map $B\to A$ preserves counits and hence sends the augmentation ideal of
$B$ into that of $A$. On classes, `Ideal.mapCotangent_toCotangent` gives
the class of the image. Naturality of `Scheme.ΓSpecIso` identifies the
corresponding global function with its geometric pullback, so `atOne_map`
and the calculation of `fibreEquiv_class` prove the square on classes.

Finally `viaSpec` transports the equivalence along the inverse of the
chosen group scheme isomorphism from a Hopf spectrum. For the affine
coordinates `AffineCoordinates.hopfSpecIso`, the equation
`AffineHopfMorphism.pullback_map` identifies the morphism on spectra
with the original morphism in these coordinates. Functoriality of
`cotangentMap` therefore transports the square, and surjectivity of
`Ideal.toCotangent` gives the equality on the whole quotient.

## Source

Fontaine, *Groupes p-divisibles sur les corps locaux* (1977), I §8.1,
printed p. 52, gives the augmentation quotient. Proposition 8.1 on printed
p. 53 relates it to invariant differentials. The proof here derives the
identity-fibre comparison and its naturality directly from affine pullback
and Kähler differentials. The source is `fontaine-1977-groupes-p-divisibles`,
SHA-256 `72f60fd449eb18610d105d807e7cd21b596b7035fa99ae0743b1775f266202c8`.

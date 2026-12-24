# The fibres of the regular endoscopic correspondence

`GaloisTransfer.EndoscopicPairCorrespondenceStatement` formulates the isomorphism and uniqueness assertions of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Lemma 9.7, pp. 396–397, for strongly regular elliptic pairs. It includes the multiplicity used in comparing (9.6.5) and (9.6.6) on p. 395. The ambient group is quasi-split with simply connected derived subgroup.

Fix a pair $p=(\gamma_0,\kappa)$ and one preimage $(A,z)$ under `ComesFrom`. Here $A$ is an elliptic endoscopic triple, a `GaloisEllipticTriple`, and $z$ is an elliptic stable class with strongly regular ambient image. For any other triple $B$ and such a class $w$, the assertion is

$$ (B,w)\longmapsto p\quad\Longleftrightarrow\quad
\exists e:A\simeq B,\quad e(z)=w.$$

`CarriesClass` tests this last equality by comparing over $\bar F$ the image of the chosen section and the target geometric class. Two such rational isomorphisms differ by a geometric inner automorphism of the target defined over $F$, that is, by a point of its adjoint group over $F$.

For the fixed triple $A$, `PairFibre` comprises precisely the stable classes giving $p$. `OuterTransport` records the effect of a representative of an element of the outer automorphism group `ExtensionDatum.Out` of the datum `A.D` via a rational isomorphism realizing that representative. The statement asks for a bijection from this outer automorphism group to `PairFibre` whose graph is exactly transport of $z$. It also asserts finiteness and the equality of the two cardinalities. Thus once a triple is fixed in the appropriate isomorphism class, the fibre contributes the multiplicity canceled by the reciprocal outer automorphism factor.

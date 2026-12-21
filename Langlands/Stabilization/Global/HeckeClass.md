# Compatible families of Frobenius classes

In *The endoscopic classification of representations*, §1.3, pp. 20–21, Arthur uses the unramified local parametrization relative to a hyperspecial compact subgroup. In §3.3, pp. 138–140, he enlarges the set of labels to allow transfers whose automorphy is unknown. `HeckeSpectrum.CA U D` is this enlarged set $C_A(G,\chi)$ for the supplied local coordinates `U` and central datum in `D`.

## Local conventions

`UnramifiedWeil` is the infinite cyclic group with chosen generator Frobenius. At a good finite place we work in the matrix realization of the local L-group over this quotient, using the local coordinates for the classes in the global L-group of §1.3. `FrobeniusLift` requires that the matrix coordinate be semisimple and that the pair belong to the L-group. `FrobeniusClass` takes its orbit under the dual group, as opposed to arbitrary matrix conjugacy. The local realization, choice of Frobenius and Satake map must correspond to the group in an application. Their construction and identification belong to the unramified correspondence and endoscopy.

`HeckeSpectrum` records a finite exceptional set, compact open subgroups, twisted L-groups, central cocycle values at Frobenius, and values of the local Hecke characters on $1_{K_v g K_v}$ for volume $1$ on $K_v$. At good places the values are normalized, bi-invariant and separate classes. `IsSphericalCharacter` requires a normalized bi-invariant spherical function $\phi$ with
$$
\sum_{x\in K_v g K_v/K_v}\phi(yx)=\widehat{1_{K_v g K_v}}(c_v)\phi(y)
$$
for every transversal in the sense of `TwistedDiscrete.IsDoubleCosetTransversal`. This expresses the eigenvalue convention behind (3.3.2) on a local basis. The auxiliary choices at exceptional places never enter a family.

## Families and compatibility

Infinite places are implicit in $S$. `U.Family S` requires that $S$ contain the exceptional set and assigns a `FrobeniusClass` at every finite $v\notin S$. `Family.restrict` forgets places as $S$ increases. `U.HeckeClass` is the quotient of pairs of a level and a family by equality almost everywhere, with `Family.toClass` the natural map. Transitivity uses the cofinite complement of the intermediate level.

`Family.Compatible` asks for a continuous character of the full adelic centre trivial on its rational points and extending $\chi$ on $X_G$. At almost all places it agrees on every central element with the corresponding Hecke eigenvalue. Indeed a central element $z$ has $K_v z K_v=z K_v$, so the eigenvalue is exactly the central scalar. `atOnePlace` inserts the local element by the finite set insertion on adelic points. `CAAt` imposes compatibility at the level of families and `CA` takes the union of their images in the quotient.

The additional `Family.Twisted` test is Arthur's $\widehat\theta_v(c_v)=c_vc(\omega_v)$ almost everywhere. Here the character twist acts by the central cocycle on the left of a Frobenius lift, as in the matrix convention for `EndoscopicDatum.conj`. `TwistCompatible` tests equality up to dual conjugation using a representative. Changing that representative preserves this condition since the twist normalizes the dual group and the cocycle value centralizes it. The enlarged set on p. 140 requires neither this test nor automorphic occurrence.

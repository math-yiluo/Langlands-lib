# The global rigid band over the geometric adeles

`Langlands.Endoscopy.Rigid.Global.AdelicBand` gives the coefficient map
used in T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`,
PDF SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
§3.5 p. 37 and p. 40 before Proposition 3.5.2.

`GeometricAdeles F` is $\bar{\mathbb A}=\bar F\otimes_F\mathbb A_F$ for
the [full adele ring](../../../Global/Adelic.md). The coefficient group
is formed by taking [band points](Band.md) over this ring at each finite
level and then the inverse limit. The topology on each of these point
groups is discrete. In particular, continuity into the limit amounts to
continuity at every level, with no requirement of a common finite field
of definition for all levels.

The action `GeometricAdeles.act` sends $a\otimes b$ to $\sigma(a)\otimes b$.
Each pure tensor is fixed by the open stabilizer of its first factor. By
intersecting two open subgroups in the addition step of tensor induction,
`exists_fixer` gives an open subgroup fixing any prescribed tensor.
At level $i$ the action on points is
$$(\sigma p)(\phi)=\sigma(p(\sigma^{-1}\phi)).$$
Intersect the open subgroup acting trivially on the characters with the
open subgroups fixing their finitely many values at $p$. This shows that
the point stabilizer is open, proving continuity of the action. The
formula commutes with transitions by equivariance of character inflation,
and continuity on the inverse limit follows by projection.

`adelizeBand` is the continuous group homomorphism from $P(\bar F)$ to
$P(\bar{\mathbb A})$ given by $a\mapsto a\otimes 1$ on each character
value. The formula on pure tensors gives equivariance at each finite
level and then `adelizeBand_smul` on the limit.

# The topology of the scalar-extended unitary scheme points

Let \(k\) be a commutative ring, \(A\) a \(k\)-algebra with a finite basis \(b\) and an involution \(\sigma\), and \(S\) a commutative \(k\)-algebra that is a topological ring. The Library's `unitaryAffinePointsEquiv b σ S` identifies the points of the unitary group scheme `unitaryGroupScheme b σ` over \(S\) with the unitary group
\[U(S)=\{u\in(S\otimes_k A)^\times : u\,\sigma(u)=1\}\]
of the scalar extension of \(\sigma\) (`(σ.baseChange S).unitary`). This module proves that this identification is a homeomorphism. The point group carries its canonical topology (`affinePointsTopologicalSpace`), induced by the values of all global regular functions. The group \(U(S)\) carries the subspace topology of the units of \(S\otimes_k A\), where \(S\otimes_k A\) has its \(S\)-module topology (`moduleTopology`).

## Declarations

In the namespace `Langlands.Shimura.AlgebraInvolution.SchemeModel`. Both topologies above are fixed in the type of the declaration.

- `unitaryAffinePointsContinuousEquiv b σ`: the isomorphism of topological groups between the points of `unitaryGroupScheme b σ` over \(S\) (as an object of `CommAlgCat`) and `(σ.baseChange S).unitary`.
- `unitaryAffinePointsContinuousEquiv_apply`: its underlying map is `unitaryAffinePointsEquiv b σ S`, by definition.

## Proof

The unitary group scheme comes with the scheme-theoretic inclusion `unitaryInclusion b σ` into the similitude group scheme `groupScheme b σ`, a closed immersion (`unitaryInclusion_isClosedImmersion`). On points over \(S\), the unitary comparison followed by the inclusion \(u\mapsto(u,1)\) of \(U(S)\) into the similitudes of the scalar extension equals the similitude comparison `affinePointsEquiv b σ S` applied after composing with `unitaryInclusion b σ`. The proof of this identity is the argument of the private lemma `unitaryAffinePointsEquiv_inclusion` in `HarrisUnitaryWeilRestriction`, repeated here. It unfolds both comparisons through the affine sections isomorphism of \(S\).

The Library's `affinePointsHomeomorph` (in `SimilitudePointTopology`) shows that the similitude comparison is a homeomorphism onto the similitudes with their tensor-unit and multiplier topology (`AlgebraInvolution.Points`).

- Continuity of the comparison: composition with a group-scheme morphism is continuous on points (`continuous_affinePointsTarget`). The first coordinate of the image in the similitudes is therefore continuous by the identity above. It is the underlying unit of the unitary element.
- Continuity of the inverse: a closed immersion is a topological embedding on points (`isEmbedding_affinePointsTarget`). It suffices that the inverse followed by `unitaryInclusion b σ` is continuous. By the identity above this map is the inverse of `affinePointsHomeomorph` applied to \(u\mapsto(u,1)\), which is continuous.

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de \(\mathrm{GL}(n)\)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`.

- §4.4, printed pp. 125–126: the comparison of trace formulas uses compactly supported smooth functions \(f_v\) on the local groups \(U(F_v)\), associated with functions \(\varphi_v\) on \(U(F_v\otimes F_c)\) through their orbital integrals (4.15). On the actual group scheme of the Library this requires a topology on its points over a local field. The module shows that the canonical point topology is the usual topology of the unitary group of \(F_v\otimes A\), so that the two descriptions of these functions agree.

The topological comparison itself is not stated by Clozel. It is derived here from the Library's similitude point topology and closed immersions.

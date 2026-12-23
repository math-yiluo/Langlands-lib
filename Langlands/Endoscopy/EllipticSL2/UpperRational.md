# Rationality of the upper splitting

`UpperRootCoordinates.isRationalSplitting` derives the rationality
condition used in the splitting invariant of Langlands–Shelstad,
*On the definition of transfer factors*, §§2.1 and 2.3. The base field
has characteristic zero, \(K\) is a separable closure, and a quadratic
extension \(F(\sqrt d)\) is embedded in \(K\). The pinning data on the
derived cover and `UpperRootCoordinates` are inputs. In particular the
pinned torus and its inclusion are given over \(F\), the root maps are
supplied with their equivariance and normalization, and the coordinates
prescribe the diagonal coroot and the two root values in the Tits product.

The proof first identifies `basePoints` with the coefficient point
comparison by projecting the scheme pullback. For the ordinary Galois
action, the contravariant coweight map is the inverse field action.
Applying this map at the transported index and cancelling the inverse action
gives the covariant coroot transformation. Evaluating gives
\[
 \sigma(\alpha_j^\vee(v))=\alpha_{\sigma j}^\vee(\sigma v)
\]
inside the group. In a faithful representation commuting with Galois,
the given diagonal formula therefore implies equality of the chosen
coroot and its conjugate on all units. `IsSplitTorus.hom_ext_kpoints`
applied to the multiplicative group proves equality of the two maps
after inclusion. The inclusion is monic and the coroot indexing is
injective, proving `UpperRootCoordinates.fixed`.

For a cyclic character lattice `eq_of_isPos_rankOne` identifies every
simple root with the chosen one. Thus the base is stable, and
`UpperRootCoordinates.rootPoint_smul` proves equivariance for all the
normalized root maps. In the elliptic case the eigenbasis isomorphism
and `ellipticProjectionIso` identify the lattice with that of the
quadratic norm-one torus, where `quadraticCharacterCoordinate` identifies
it with \(\mathbb Z\). Finally `UpperRootCoordinates.presentation` uses
this rationality proof in `toPresentation` to obtain the splitting
presentation for the geometric transfer-factor calculation.

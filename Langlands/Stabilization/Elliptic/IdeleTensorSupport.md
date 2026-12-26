# Invariant tensors of idèles modulo norms and corestrictions

Let $E/F$ be a finite Galois extension of number fields, $G=\operatorname{Gal}(E/F)$, $J_E$ the
idèles of $E$ as a representation of $G$ (`relativeIdeleRepresentation F E`) and $X$ a
representation of $G$ whose underlying module is finite and free. Choose a finite place
`wf v` of $E$ above every finite place $v$ of $F$ and an infinite place `wi v` above every
infinite place $v$ (`hwi`). The module `Langlands.Stabilization.Elliptic.IdeleTensorSupport`
proves that every invariant of $J_E\otimes X$ is, in degree-zero Tate cohomology, a sum of
corestrictions from the decomposition groups of the chosen places.

## Blocks

The Library presents $J_E$ as the restricted product of the coinduced blocks
$\operatorname{Coind}(E_w^\times)$ of the places of $F$ with respect to the integral blocks
$\operatorname{Coind}(U_w)$ (`ideleBlock`, `ideleIntegralBlock`, `ideleBlockProjection`,
`isRestrictedProduct_ideleBlock`). In this module:

- `blockSubgroup wf wi i` is the decomposition subgroup of the block $i$: the image of
  `FundamentalClass.decompositionHom v (wf v)` at a finite place, the image of the stabilizer
  of `wi v` at an infinite place;
- `blockSection wf wi i` is the semilocal section of the block (`ideleSemilocalSection`,
  `infiniteSemilocalSection`), and `blockLocal wf wi i` the endomorphism
  "coordinate at the chosen place, then the idèle concentrated there" of $J_E$, which commutes
  with `blockSubgroup` (`blockLocal_comm`);
- `blockSection_blockProjection`: section after projection is the coset sum
  `cosetConj` of `blockLocal` (by `coindSum_comp_hom`);
- `blockProjection_blockSection` and `blockProjection_blockSection_of_ne`: projection after
  section is the identity on the same block and zero on the other blocks. For two finite or two
  infinite places this is the Library's orthogonality
  (`ideleSemilocalSection_comp_ideleLocalProjection_of_ne`,
  `infiniteSemilocalSection_comp_infiniteLocalProjection_of_ne`); between a finite and an
  infinite place it holds because idèles concentrated at a finite place have trivial infinite
  coordinates and conversely (`infiniteCoordinateLinear_ideleSemilocalSection`,
  `ideleCoordinateLinear_infiniteSemilocalSection`,
  `ideleCoordinate_relativeIdeleAut_ofCompletion`).
- `finite_integralBlock_not_norm`: outside the ramified finite places and the infinite places,
  every invariant of $\operatorname{Coind}(U_w)\otimes X$ is a norm, by Shapiro's lemma for norms
  (`RestrictedNorms.coind_tensor_mem_normImage`) and the unramified case
  `UnramifiedTensorNorm.integral_norm`.

## Results

**`zeroClass_mem_iSup_range_corestriction`.** For every invariant $t$ of $J_E\otimes X$, the
class of $t$ in $\widehat H^0(G,J_E\otimes X)$ lies in
$\sum_i\operatorname{Cor}_{D_i}\widehat H^0(D_i,J_E\otimes X)$, $D_i=$ `blockSubgroup wf wi i`.

*Proof.* `RestrictedNorms.exists_sum_blocks` writes $t$ as a finite sum of block parts
$(\sigma_i\pi_i\otimes 1)(t)$ plus a norm. Each block part is
$(\mathrm{cosetConj}(\text{blockLocal})\otimes 1)(t)$, which by `cosetConj_tensor` is the coset
norm from $D_i$ of a $D_i$-invariant; its class is a corestriction
(`corestrictionZero_zeroClass`), and the norm has class zero.

**`range_map_le_iSup_range_corestriction`.** For every morphism $\pi\colon J_E\to C$ (for
instance the quotient by principal idèles), the image of
$\widehat H^{2+(-2)}(G,J_E\otimes X)$ in $\widehat H^{2+(-2)}(G,C\otimes X)$ is contained in
$\sum_i\operatorname{Cor}_{D_i}\widehat H^{2+(-2)}(D_i,C\otimes X)$, by naturality of
corestriction (`corestriction_naturality`). This is the hypothesis `hsupp` of
`Langlands.Tate.range_tensor_map_eq` in degree $n=-2$.

## Mathematical origin

This is the finite-support step in the computation of $\widehat H^0(G, C_E\otimes X)$ modulo
the image of the idèles, which underlies the duality for tori over number fields reviewed in
Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), §3.4: almost all local
factors of an invariant idèle tensor are unramified units, whose Tate cohomology vanishes, and
the remaining finitely many factors are corestricted from the decomposition groups. The
arrangement through block sections and coset norms is internal to the Library.

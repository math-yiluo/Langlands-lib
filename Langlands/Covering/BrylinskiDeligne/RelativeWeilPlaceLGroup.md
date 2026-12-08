# Local–global maps of L-groups over relative Weil groups at the finite places

The module `Langlands.Covering.BrylinskiDeligne.RelativeWeilPlaceLGroup` supplies the inputs
\(W\), \(\rho\), \(\tau\) and \(\theta\) that the map `finitePlaceLGroupLocalGlobal` of
[the module `PadicPlaceLGroup`](PadicPlaceLGroup.md) takes as hypotheses. It builds them from the
Library's class field theory:

- \(W\) is the relative Weil group \(W_{L/K}\) = `RelativeWeilGroup c K L` of a finite Galois
  extension \(L/K\) of number fields, for a class family `c` satisfying
  `RelativeWeilGroup.IsArithmeticClassFamily`;
- \(\rho\) is `relativeWeilPowerClass K n c L` of
  [the number-field global L-group](NumberFieldGlobalLGroup.md);
- \(\tau\) is a continuous homomorphism from the local Weil group of the \(p\)-adic field
  \(K_v\) = `finitePlacePadicField v` to \(W_{L/K}\), built from a local-to-relative Weil map;
- \(\theta\) is `dualGroupPointsBaseChange pK Q n` of [the dual group base change](DualGroupBaseChange.md).

The resulting homomorphism goes from Weissman's L-group of the base change of a lattice datum to
\(K_v\) to the global L-group extension of the lattice datum over \(W_{L/K}\).

**The maps of this module are over the relative Weil group \(W_{L/K}\) of a finite Galois
extension \(L/K\), not over the absolute Weil group \(W_K\) of Gan–Gao §13.2.**

All declarations are in the namespace `Langlands.Covering.BrylinskiDeligne`.

## Arithmetic class families exist

- `exists_isArithmeticClassFamily : ∃ c : FundamentalClass.ClassFamily.{u},
  RelativeWeilGroup.IsArithmeticClassFamily c`, in every universe `u`.

`IsArithmeticClassFamily c` asks for a family `I` of local invariant families, one for each
prime \(p\), that satisfy the relative class formation laws and the arithmetic normalization,
and for which `c` generates, is compatible with restriction and inflation, and is locally
compatible with `I`. The proof takes `I p` to be the family chosen from
`ClassFieldTheory.Local.localRelativeClassFormation p`, which proves both properties. It then
applies the second part of `globalFundamentalClassStatement` to `I`, which yields a class family
`c` with the four global properties.

So the hypothesis `hc : RelativeWeilGroup.IsArithmeticClassFamily c` of the rest of the module
can be satisfied. It is the only hypothesis of the module that is a statement of class field
theory, and it is proved here, not assumed.

## Two models of \(K_v\)

Let \(K\) be a number field (`K : Type`) and `v : HeightOneSpectrum (𝓞 K)` a finite place. The
carrier of `finitePlacePadicField v` is the completion of \(K\) for the absolute value
`adicAbv K v`. Library results on Weil groups of completions use instead the adic completion
`v.adicCompletion K`, packaged as the \(p\)-adic fields `padicField v` and `padicFieldAt v h`.
Mathlib's idèle class group also uses the adic completion. The comparison between the two models
is the ring isomorphism `finitePlaceCompletionRingEquiv v` from the first to the second.

Like `PadicPlaceLGroup`, the module uses the local instances
`finitePlaceLocalArtinCompletionValuativeRel` and
`finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField`, and `idelesModPowCommGroup` with
high priority.

- `finitePlacePadicField_canonicalTopology v`: the canonical topology of the \(p\)-adic field
  `finitePlacePadicField v` is the completion topology. The proof rewrites with
  `PadicField.canonicalTopologicalData_topology` and with
  `PadicField.TopologicalData.eq_canonicalTopologicalData` for `finitePlaceTopologicalData v`,
  which says that the canonical realization is this realization. Its topology is the
  completion topology by definition.
- `continuous_finitePlaceCompletionRingEquiv v`: `finitePlaceCompletionRingEquiv v` is
  continuous for this canonical topology. After the rewrite above this follows from
  `finitePlaceCompletionRingHom_isometry v`.
- `residuePrime_eq_finitePlaceResidueChar v : residuePrime v = finitePlaceResidueChar v`. The
  rational prime below \(v\) is the residue characteristic of `finitePlacePadicField v`. This is
  `LocalFactor.NonabelianBrauer.residuePrime_eq_of_ringEquiv` applied to the inverse ring
  isomorphism `(finitePlaceCompletionRingEquiv v).symm`, whose own inverse is continuous by the
  previous lemma.
- `ideleClassPowerClass_ofAdicCompletion v n x`: for \(n>0\) and a unit `x` of
  `finitePlacePadicField v`, the class in \(\mathbb A^\times/K^\times\mathbb A^{\times n}\) of
  the idèle class `IdeleClassGroup.ofAdicCompletion (𝓞 K) K v` of `x` is the image of the class
  of `x` under `finitePlaceIdeleModPow v n`, followed by the quotient map by
  `principalIdeleModPow`. Here `x` is read in the adic completion through
  `finitePlaceCompletionUnitsContinuousMulEquiv v`, and the class is taken with
  `ideleClassPowerClass K n`. The proof first unfolds `ideleClassPowerClass`: it is the inverse
  of the comparison `IdeleGroup.ideleClassGroupEquivMathlib K`, then the quotient by \(n\)-th
  powers, then `ideleClassModPowEquiv`. By
  `IdeleGroup.ideleClassGroupEquivMathlib_finitePlaceIdeleClass`, the inverse comparison carries
  Mathlib's idèle class at \(v\) of the unit of the adic completion to
  `IdeleGroup.finitePlaceIdeleClass v` of the same unit. The remaining equation holds by
  definition.

## The map from the local Weil group of \(K_v\) to \(W_{L/K}\)

Let `L : Type` be a number field with `[Algebra K L] [IsGalois K L]`. Let `c` be a class family
of universe 0 with `hc : RelativeWeilGroup.IsArithmeticClassFamily c`.

- `exists_finitePlaceRelativeWeilMap hc L v` proves that there is a continuous homomorphism
  `τ : Weil.Local.localWeilGroup (finitePlacePadicField v) →ₜ* RelativeWeilGroup c K L` with
  two properties.
  - (a) There are `h : residuePrime v = finitePlaceResidueChar v`, a
    \(\mathbb Q_p\)-algebra isomorphism `f` from the carrier of `finitePlacePadicField v` to
    that of `padicFieldAt v h`, a place `w : FinitePlacesAbove L v`, a reciprocity candidate
    `e` of `towerPadicField v w.1`, and
    `ι : Weil.Local.localWeilGroup (padicField v) →ₜ* RelativeWeilGroup c K L` such that
    `RelativeWeilGroup.IsLocalRelativeWeilMap v w.1 e ι` holds and
    `τ g = ι (completionWeilEquiv v h (finitePlacePadicField v) f g)` for every `g`.
  - (b) For every `n` with `[NeZero n]` and every `g`, `relativeWeilPowerClass K n c L (τ g)`
    equals `finitePlaceIdeleModPow v n (weilPowerClass (finitePlacePadicField v) n g)` followed
    by the quotient map `QuotientGroup.mk' (principalIdeleModPow (K := K) (n := n)).range` to
    \(\mathbb A^\times/K^\times\mathbb A^{\times n}\). Here `finitePlaceIdeleModPow v n` inserts
    a class at \(v\) into \(\mathbb A^\times/\mathbb A^{\times n}\). The composite
    \(K_v^\times/K_v^{\times n}\to\mathbb A^\times/K^\times\mathbb A^{\times n}\) need not be
    injective. For \(K=\mathbb Q\), \(v=2\) and \(n=8\), the class of \(16\) in
    \(\mathbb Q_2^\times/\mathbb Q_2^{\times 8}\) is nontrivial, since \(16\) has valuation
    \(4\). But \(16\) is an eighth power \(b_p^8\) of a unit \(b_p\) in every \(\mathbb Q_p\)
    with \(p\) odd: one of \(2\), \(-2\), \(-1\) is a square there, and
    \((\sqrt2)^8=(\sqrt{-2})^8=(1+\sqrt{-1})^8=16\). It is also an eighth power in
    \(\mathbb R\). With \(b_2=1\), the idèle with \(16\) at \(2\) and \(1\) elsewhere is the
    principal idèle \(16\) times \(b^{-8}\), so its class is trivial.
- `finitePlaceRelativeWeilMap hc L v` is such a `τ`, selected by classical choice
  (`Classical.choose`) applied to `exists_finitePlaceRelativeWeilMap hc L v`. The module states
  no uniqueness. Property (a) supplies existential factorization data `h`, `f`, `w`, `e`, `ι`
  for the selected map.
- `finitePlaceRelativeWeilMap_isLocalRelativeWeilMap hc L v` states (a) for it.
- `relativeWeilPowerClass_finitePlaceRelativeWeilMap hc L v n g` states (b) for it.

### Sign conventions

Three normalizations meet in (b), and the two inverses cancel.

1. **Geometric local reciprocity.** `weilPowerClass F n` (in `LocalLGroup`) is the reciprocity
   map `LocalFactor.RankOne.reciprocityUnits F (LocalClassField.canonicalStandaloneReciprocity
   F)`, followed by the quotient map to \(F^\times/F^{\times n}\). It is geometrically
   normalized: a geometric Frobenius goes to an element of valuation one.
2. **The inverse in the transfer reciprocity.** `RelativeWeilGroup.localTransferReciprocity` is
   the Library's form, for relative Weil groups and with \(E=F\) in Tate's notation, of
   Tate (1979), Proposition (1.6.1). For a local-to-relative Weil map `ι` and every geometric
   reciprocity candidate `e'` of `padicField v`, it gives
   `transfer c K L (ι g) = (IdeleClassGroup.ofAdicCompletion (𝓞 K) K v (reciprocityUnits
   (padicField v) e' g))⁻¹` (`HasLocalTransferReciprocity`). The inverse appears because the
   Library embeds the coefficients \(C_L\) into \(W_{L/K}\) by Tate's embedding composed with
   inversion. This is explained in `LocalRelativeWeilTransferStatement` and in
   `IsLocalRelativeWeilMap`.
3. **The inverse in `relativeWeilPowerClass`.** `relativeWeilPowerClass K n c L` sends
   \(x\in W_{L/K}\) to `(ideleClassPowerClass K n (transfer c K L x))⁻¹`.

So `relativeWeilPowerClass ∘ τ` is the geometric local reciprocity class, inserted at \(v\)
into \(\mathbb A^\times/\mathbb A^{\times n}\) and passed to
\(\mathbb A^\times/K^\times\mathbb A^{\times n}\), without a sign. This is the compatibility that `finitePlaceLGroupLocalGlobal` requires of \(\rho\) and
\(\tau\).

### Proof of `exists_finitePlaceRelativeWeilMap`

1. `h` is `residuePrime_eq_finitePlaceResidueChar v`. `f` is
   `completionAlgEquivOfContinuous v (finitePlacePadicField v) h` applied to
   `(finitePlaceCompletionRingEquiv v).symm` and `continuous_finitePlaceCompletionRingEquiv v`.
   It is the \(\mathbb Q_p\)-algebra isomorphism whose underlying map is
   `finitePlaceCompletionRingEquiv v`.
2. `w` is an arbitrary element of the nonempty type `FinitePlacesAbove L v`.
   `LocalClassField.geometricWeilReciprocityExistenceUniqueness`, applied to
   `towerPadicField v w.1` with its canonical realization, gives a reciprocity candidate `e`
   with the geometric reciprocity relation. Destructuring `hc` gives a local family `I` and the
   four global properties of `c`. `localRelativeWeilMapExistence` applied to them, `w` and `e`
   gives `ι` with `IsLocalRelativeWeilMap v w.1 e ι`.
3. `τ` is `ι` composed with \(\varphi\) = `completionWeilEquiv v h (finitePlacePadicField v) f`.
   Property (a) holds by definition.
4. For (b), `exists_geometric_completionReciprocity`, applied to the candidate
   `canonicalStandaloneReciprocity` of `finitePlacePadicField v` and to
   `canonicalStandaloneReciprocity_geometric`, gives a geometric candidate `e'` of
   `padicField v`. Its reciprocity map satisfies \(\mathrm{rec}_{e'}(\varphi g) =
   f(\mathrm{rec}_{K_v}(g))\). On units this says that
   `reciprocityUnits (padicField v) e' (φ g)` is
   `finitePlaceCompletionUnitsContinuousMulEquiv v` applied to the reciprocity unit of `g`
   in `finitePlacePadicField v`.
5. `localTransferReciprocity` with `e'` gives `transfer c K L (ι (φ g))` as the inverse of the
   idèle class at \(v\) of that unit. Unfolding `relativeWeilPowerClass` and rewriting with this
   equation, the unit equation of step 4, `map_inv` and `inv_inv` leaves
   `ideleClassPowerClass K n` of Mathlib's idèle class at \(v\).
   `ideleClassPowerClass_ofAdicCompletion` turns this into the image of the class of the
   reciprocity unit under `finitePlaceIdeleModPow v n`. That class is
   `weilPowerClass (finitePlacePadicField v) n g` by definition.

The other declarations of this section are `Classical.choose` and the two parts of
`Classical.choose_spec` of this theorem.

## The homomorphism of L-groups

Fix \(n\) with `[NeZero n]`, `hζ : (primitiveRoots n K).Nonempty`,
`ε : rootsOfUnity n K →* ℂˣ`, a lattice datum `𝔈 : LatticeDatum P Q E` of a split pinning `P` of
a group scheme `G` over \(K\) with `Q : WeylInvariantQuadraticForm P`, and a base change
`pK : P.BaseChange (finitePlacePadicField v).Carrier` of the pinning to \(K_v\).

- `finitePlaceRelativeLGroupLocalGlobal hc L v n hζ ε 𝔈 pK` is a homomorphism from
  `LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n _ (finitePlaceRootsCharacter v n
  hζ ε)` to `NumberFieldGlobalLGroup 𝔈 n hζ ε (relativeWeilPowerClass K n c L)`. It is
  `finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK θ hθ ρ τ hρ` with
  - \(\theta\) the underlying homomorphism of the isomorphism
    `dualGroupPointsBaseChange pK Q n`, and \(h_\theta\) =
    `dualGroupPointsBaseChange_dualCentreCharacter pK Q n`;
  - \(\rho\) = `relativeWeilPowerClass K n c L`;
  - \(\tau\) the underlying homomorphism of `finitePlaceRelativeWeilMap hc L v`, and
    \(h_\rho\) = `relativeWeilPowerClass_finitePlaceRelativeWeilMap hc L v n`.
- `finitePlaceRelativeLGroupLocalGlobal_inl`: on the dual groups, the maps `inl` of
  `localLGroupExtension` and `numberFieldGlobalLGroupExtension`, the homomorphism is
  `dualGroupPointsBaseChange pK Q n`. This is `finitePlaceLGroupLocalGlobal_inl`.
- `finitePlaceRelativeLGroupLocalGlobal_rightHom`: it covers
  `finitePlaceRelativeWeilMap hc L v`. The projection `rightHom` of the global extension of its
  value is `finitePlaceRelativeWeilMap hc L v` of the projection of the argument. This holds by
  definition (`rfl`).

## Mathematical origin and scope

Gan and Gao, in §13.2 of the source below, define the global L-group extension of a
Brylinski–Deligne cover of a split group over a number field \(k\) with \(|\mu_n(k)|=n\). They
form the global fundamental sequence, an extension of \(\mathbb A^\times/k^\times\mathbb
A^{\times n}\) by the centre \(Z(G^\vee)\) of the dual group. Pulling it back to the global
Weil group \(W_k\) and pushing it out to \(G^\vee\) gives the global L-group extension
\({}^LG_{\mathbb A}\). For each place \(v\) of \(k\) it fits into a commutative diagram with
vertical maps \({}^LG_v\to{}^LG_{\mathbb A}\) and \(W_{k_v}\to W_k\), equal to the identity on
\(G^\vee\). Since the group is split, the dual group is the same over \(k\) and over each
\(k_v\).

At a finite place \(v\), this module gives the vertical maps of that diagram with the following
changes.

- The global Weil group \(W_k\) is replaced by the relative Weil group \(W_{L/K}\) of a finite
  Galois extension \(L/K\), and \(W_{k_v}\to W_k\) by `finitePlaceRelativeWeilMap hc L v`. The
  map \(W_{L/K}\to\mathbb A^\times/K^\times\mathbb A^{\times n}\) is `relativeWeilPowerClass`,
  built from the transfer \(W_{L/K}\to C_K\). The module does not treat the absolute Weil
  group \(W_K\).
- The identity of \(G^\vee\) is replaced by the isomorphism `dualGroupPointsBaseChange pK Q n`
  between the complex points of the dual groups built from the base-changed datum over \(K_v\)
  and from the datum over \(K\).
- The local row is `LocalLGroup` of the \(p\)-adic field `finitePlacePadicField v`, as in
  `PadicPlaceLGroup`.

The commutativity of the diagram consists of `finitePlaceRelativeLGroupLocalGlobal_inl` and
`finitePlaceRelativeLGroupLocalGlobal_rightHom`. The compatibility of the reciprocity maps that
makes the map exist is property (b).

Real and complex places and function fields are not treated here.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (PDF page =
  printed page + 18). §13 and §13.1, printed p. 243 (PDF p. 261): the number field \(k\) and
  the degree \(n\) with \(|\mu_n(k)|=n\). §13.2, printed pp. 244–245 (PDF pp. 262–263): the dual group over \(k\)
  and \(k_v\), the global fundamental sequence, the global L-group extension over \(W_k\), and
  the diagram for each place.
- J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part II (1979),
  registered as `tate-1979-number-theoretic-background`. Proposition (1.6.1), p. 8: the
  compatibility of the local and global reciprocity maps that underlies
  `localTransferReciprocity`. The comparison of its sign with the Library's convention is in
  `LocalRelativeWeilTransferStatement`.

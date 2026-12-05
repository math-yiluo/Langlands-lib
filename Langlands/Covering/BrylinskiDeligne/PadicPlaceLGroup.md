# The local L-group at a finite place of a number field and the global L-group

The module `Langlands.Covering.BrylinskiDeligne.PadicPlaceLGroup` presents the completion
\(K_v\) of a number field \(K\) at a finite place \(v\) as a \(p\)-adic field. It shows that
the Hilbert pairing of this \(p\)-adic field, used by `LocalLGroup`
([the local L-group](LocalLGroup.md)), is the local Hilbert pairing of \(K\) at \(v\), used by
the idelic Hilbert pairing of [the number-field global L-group](NumberFieldGlobalLGroup.md).
With this comparison, the map of [the local–global module](LocalGlobalLGroup.md) becomes a
homomorphism from `LocalLGroup` of the base-changed lattice datum, over the local Weil group, to
the global L-group extension of the lattice datum over \(K\).

## The Hilbert symbol of a \(p\)-adic field

- `hilbertNormResidue_topologicalData F T hζ a b`: for a \(p\)-adic field `F : PadicField.{0}
  p` and any realization `T : F.TopologicalData` of it as a nonarchimedean local field, the
  Hilbert norm-residue symbol `hilbertNormResidue` formed with the topology, valuation and
  local-field structure of `T` equals the one formed with
  `F.canonicalTopologicalData`. The proof rewrites with
  `PadicField.TopologicalData.eq_canonicalTopologicalData`, which says that every realization
  of a \(p\)-adic field is its canonical one.

## The completion at a finite place as a \(p\)-adic field

Let \(K\) be a number field and `v : HeightOneSpectrum (𝓞 K)` a finite place, with completion
\(K_v\) = `placeCompletion K (.inl v)`, the completion of \(K\) for the \(v\)-adic absolute
value. The module uses the local instances `finitePlaceLocalArtinCompletionValuativeRel` and
`finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField` on \(K_v\). These are the valuation
and the local-field structure that `KTheory.finiteHilbertSymbol` and the idelic Hilbert pairing
of `NumberFieldIdelicHilbert` use.

- `finitePlaceLocalFieldData v : LocalFieldData (placeCompletion K (.inl v))` packages the
  completion topology with these instances (`LocalFieldData.ofInstances`).
- `finitePlaceResidueChar v` is the characteristic \(p\) of its residue field. It is prime
  (instance `finitePlaceResidueChar_fact`, from `LocalFieldData.residueCharacteristic_prime`),
  and the residue field has characteristic \(p\) (`finitePlaceResidueField_charP`). \(K_v\) has
  characteristic zero (`placeCompletion_inl_charZero`, since \(K\to K_v\) is injective).
- `finitePlacePadicField v : PadicField.{0} (finitePlaceResidueChar v)` is
  `LocalFieldData.toPadicField` of this local-field datum. Its carrier is \(K_v\) and its field
  operations are those of \(K_v\), by definition (`LocalFieldData.toPadicField_carrier`).
  `finitePlaceTopologicalData v` is its realization by the topology and valuation of
  `finitePlaceLocalFieldData v` (`LocalFieldData.toPadicTopologicalData`).
- Instance `finitePlacePadicField_algebra`: the algebra structure of \(K_v\) over \(K\),
  carried to the carrier of `finitePlacePadicField v`.

Fix \(n>0\), a primitive \(n\)-th root of unity of \(K\) (`hζ`) and
`ε : rootsOfUnity n K →* ℂˣ`.

- `primitiveRoots_finitePlacePadicField_nonempty v n hζ`: \(K_v\) contains a primitive \(n\)-th
  root of unity (`primitiveRoots_finitePlaceCompletion_nonempty`).
- `finitePlaceRootsCharacter v n hζ ε : rootsOfUnity n K_v →* ℂˣ` is \(\varepsilon\) composed
  with the inverse of the isomorphism \(\mu_n(K)\simeq\mu_n(K_v)\) induced by \(K\to K_v\)
  (`rootsOfUnityEquivOfRingHom`).
- `complexHilbertPairing_finitePlacePadicField`: the pairing
  `complexHilbertPairing (finitePlacePadicField v) n _ (finitePlaceRootsCharacter v n hζ ε)` on
  \(K_v^\times/K_v^{\times n}\) of `LocalLGroup` equals
  `placeComplexHilbertPairing K n hζ ε (.inl v)` of `NumberFieldGlobalLGroup`. Both are checked
  on classes of units. The first is the Hilbert symbol for the canonical realization of the
  \(p\)-adic field, followed by the transported character. The second is the Hilbert symbol for
  the instances above, carried back to \(\mu_n(K)\) and followed by \(\varepsilon\). The two
  Hilbert symbols agree by `hilbertNormResidue_topologicalData` applied to
  `finitePlaceTopologicalData v`.

## The homomorphism of L-groups

- `finitePlaceIdeleModPow v n` is the inclusion `singlePlaceIdeleModPow (.inl v)` of
  \(K_v^\times/K_v^{\times n}\) into \(\mathbb A_K^\times/\mathbb A_K^{\times n}\) at \(v\),
  with domain the classes of `finitePlacePadicField v`.
- `ideleComplexHilbertPairing_finitePlaceIdeleModPow`: the idelic Hilbert pairing through
  \(\varepsilon\) of two classes supported at \(v\) is the Hilbert pairing of
  `finitePlacePadicField v` through `finitePlaceRootsCharacter`.
- `ideleComplexHilbertPairing_principal_finitePlaceIdeleModPow`: the idelic pairing of a
  principal class \(b\) and a class \(a\) supported at \(v\) is that local pairing of the image
  of \(b\) in \(K_v^\times/K_v^{\times n}\) (`unitsModPowMap`) and \(a\).

Both follow from `ideleComplexHilbertPairing_singlePlace` and
`ideleComplexHilbertPairing_principal_singlePlace` of `LocalGlobalLGroup` with
`complexHilbertPairing_finitePlacePadicField`.

Let `𝔈 : LatticeDatum P Q E` be a lattice datum of a split pinning `P` over \(K\) and
`pK : P.BaseChange (finitePlacePadicField v).Carrier` a base change of the pinning to \(K_v\).
The inputs are:

- `θ : DualGroupPoints (Q.baseChange pK) n →* DualGroupPoints Q n` with `hθ`:
  \(\theta\) carries `dualCentreCharacter (Q.baseChange pK) n ψ` to
  `dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ)`;
- `ρ : W →* IdelesModPrincipalPow K n` for a group \(W\);
- `τ : Weil.Local.localWeilGroup (finitePlacePadicField v) →* W` with `hρ`: \(\rho(\tau w)\)
  is the class of `finitePlaceIdeleModPow v n (weilPowerClass (finitePlacePadicField v) n w)`.

Then:

- `finitePlaceLGroupLocalGlobal v n hζ ε 𝔈 pK θ hθ ρ τ hρ` is a homomorphism from
  `LocalLGroup (finitePlacePadicField v) (𝔈.baseChange pK) n _ (finitePlaceRootsCharacter v n
  hζ ε)` to `NumberFieldGlobalLGroup 𝔈 n hζ ε ρ`. It is `LatticeDatum.lGroupLocalGlobal` with the
  local pairing of `finitePlacePadicField v`, \(\varphi\) = `finitePlaceIdeleModPow v n`, the
  two pairing lemmas above, \(\zeta_v\) = `dualCentreCharacter (Q.baseChange pK) n` and
  \(\rho_v\) = `weilPowerClass (finitePlacePadicField v) n`.
- `finitePlaceLGroupLocalGlobal_inl`: on the dual groups (`localLGroupExtension` and
  `numberFieldGlobalLGroupExtension`) it is \(\theta\).
- `finitePlaceLGroupLocalGlobal_rightHom`: it covers \(\tau\).
- `finitePlaceLGroupLocalGlobal_kerSplitting`: it carries the splitting
  `localLGroupKerSplitting` over the kernel of `weilPowerClass` to
  `numberFieldGlobalLGroupKerSplitting` over the kernel of \(\rho\).

## Mathematical origin and scope

Gan and Gao construct Weissman's L-group extension of a Brylinski–Deligne cover of a split
group over a local field \(F\) in §5.2: an extension of \(F^\times/F^{\times n}\) by the centre
of the dual group, pushed out to the dual group and pulled back along \(W_F\to
F^\times/F^{\times n}\). In §13 the field \(k\) is a number field with \(|\mu_n(k)|=n\). In
§13.2 they form the global L-group extension over \(W_k\) in the same way, with
\(\mathbb A^\times/k^\times\mathbb A^{\times n}\) in place of \(F^\times/F^{\times n}\), and draw
for each place \(v\) of \(k\) a commutative diagram with vertical maps
\({}^LG_v\to{}^LG_{\mathbb A}\) and \(W_{k_v}\to W_k\). Both rows have the same complex dual
group \(G^\vee\): since the group is split, the dual group is defined in the same way over \(k\)
and over each \(k_v\). At a finite place \(v\), the field \(k_v\) is a finite extension of
\(\mathbb Q_p\). This module gives the homomorphism of that diagram from the Library's
`LocalLGroup`, formed over the \(p\)-adic field `finitePlacePadicField v` with its local Weil
group and reciprocity class `weilPowerClass`. The comparison of Hilbert symbols holds because,
by `PadicField.TopologicalData.eq_canonicalTopologicalData`, a \(p\)-adic field of the Library
has only its canonical realization as a local field.

The module takes the following as inputs and proves nothing about them:

- the homomorphism \(\theta\) of dual groups. In the source the two dual groups are the same
  group \(G^\vee\), and the diagram has it in both rows;
- the group \(W\), the map \(\rho\) and the homomorphism \(\tau\) together with `hρ`. In the
  source these are the global Weil group with its map to
  \(\mathbb A^\times/k^\times\mathbb A^{\times n}\) and the map \(W_{k_v}\to W_k\). The module
  constructs no global Weil group or global reciprocity map, and states no compatibility of
  the reciprocity map of `finitePlacePadicField v` with global class field theory.

Real and complex places (`ArchimedeanLGroup`) and function fields are not treated here.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`; PDF page =
  printed page + 18). §5, printed p. 212 (PDF p. 230), for the setting of a split group over a
  local field. §5.2, printed pp. 213–215 (PDF pp. 231–233), on the local L-group extension.
  §13, printed p. 243 (PDF p. 261), for the number field \(k\) with \(|\mu_n(k)|=n\). §13.2,
  printed pp. 244–245 (PDF pp. 262–263), on the dual group over \(k\) and \(k_v\), the global
  L-group extension and the diagram for each place.

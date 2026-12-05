# The local L-groups at the infinite places of a number field and the global L-group

The module `Langlands.Covering.BrylinskiDeligne.ArchimedeanPlaceLGroup` identifies the
completion \(K_w\) of a number field \(K\) at an infinite place \(w\) with \(\mathbb R\) (real
\(w\)) or \(\mathbb C\) (complex \(w\)). It compares the Hilbert pairing of `RealLGroup` or
`ComplexLGroup` ([the archimedean L-groups](ArchimedeanLGroup.md)) with the local Hilbert
pairing of \(K\) at \(w\), which the idelic Hilbert pairing of
[the number-field global L-group](NumberFieldGlobalLGroup.md) uses. With this comparison, the
map of [the local–global module](LocalGlobalLGroup.md) becomes a homomorphism from the real or
complex L-group of the base-changed lattice datum to the global L-group extension of the lattice
datum over \(K\). Every declaration of the module is a definition or a proved theorem.

## Power classes along a ring homomorphism

- `unitsModPowMapOfRingHom n f : UnitsModPow R n →* UnitsModPow S n`, for fields \(R,S\) and a
  ring homomorphism \(f:R\to S\), is the map
  \(R^\times/R^{\times n}\to S^\times/S^{\times n}\) induced by \(f\) on units
  (`QuotientGroup.map`); `unitsModPowMapOfRingHom_mk` gives its value on the class of a unit.

Throughout, \(K\) is a number field (a field `K : Type` with `[NumberField K]`, the setting of
`NumberFieldGlobalLGroup`), \(n>0\), `hζ` says that \(K\) contains a primitive \(n\)-th root of
unity, and `ε : rootsOfUnity n K →* ℂˣ`.

## Real places

Let \(w\) be a real place (`hw : w.IsReal`). Mathlib's
`InfinitePlace.Completion.ringEquivRealOfIsReal hw` is the ring isomorphism \(K_w\simeq\mathbb R\)
extending the real embedding `InfinitePlace.embedding_of_isReal hw` of \(K\). Since \(K\) has a
real embedding and contains a primitive \(n\)-th root of unity, \(n=1\) or \(n=2\)
(`eq_one_or_eq_two_of_isReal hζ hw`); this is the proof of `n = 1 ∨ n = 2` that the real L-group
is formed with.

- `realPlaceRingHom hw : ℝ →+* placeCompletion K (.inr w)` is the inverse isomorphism
  \(\mathbb R\to K_w\).
- `realPlaceIdeleModPow hw n : UnitsModPow ℝ n →* IdelesModPow K n` is
  \(\mathbb R^\times/\mathbb R^{\times n}\to K_w^\times/K_w^{\times n}\) (through
  `realPlaceRingHom hw`) followed by the inclusion `singlePlaceIdeleModPow (.inr w)` at \(w\).
- `realPlaceRootsCharacter hw n hζ ε : rootsOfUnity n ℝ →* ℂˣ` is \(\varepsilon\) composed with
  the inverse of the isomorphism \(\mu_n(K)\simeq\mu_n(\mathbb R)\) induced by the real embedding
  (`rootsOfUnityEquivOfRingHom`). This is the identification \(\mu_n(k_v)=\mu_n(k)\) of the
  local and global coefficient groups in Gan–Gao §13.1.
- `placeComplexHilbertPairing_realPlace`: carried to \(\mathbb R^\times/\mathbb R^{\times n}\)
  along `realPlaceRingHom hw`, the pairing `placeComplexHilbertPairing K n hζ ε (.inr w)` is
  `realLGroupPairing n _ (realPlaceRootsCharacter hw n hζ ε)`. On the classes of units \(a,b\)
  the first is \(\varepsilon\) of the Steinberg symbol `infinitePlaceSteinbergSymbol hζ w`, which
  at a real place is the real Hilbert symbol of the images under \(K_w\to\mathbb R\), carried
  back to \(\mu_n(K)\). The composite \(\mathbb R\to K_w\to\mathbb R\) is the identity, so this is
  `realHilbertSymbol` of \(a,b\) followed by the transported character.
- `ideleComplexHilbertPairing_realPlaceIdeleModPow`: the idelic Hilbert pairing through
  \(\varepsilon\) of two classes supported at \(w\) is `realLGroupPairing` with the transported
  character (from `ideleComplexHilbertPairing_singlePlace` of `LocalGlobalLGroup`).

The base change of a pinning to \(\mathbb R\) uses an algebra structure `[Algebra K ℝ]`. The
module assumes `halg : ∀ x, algebraMap K ℝ x = InfinitePlace.embedding_of_isReal hw x`, so the
algebra map is the real embedding of \(w\).

- `unitsModPowMapOfRingHom_realPlace_unitsModPowMap`: under `halg`, the map
  \(K^\times/K^{\times n}\to\mathbb R^\times/\mathbb R^{\times n}\) (`unitsModPowMap K ℝ n`)
  followed by `realPlaceRingHom hw` is `unitsModPowMap K (placeCompletion K (.inr w)) n`.
- `ideleComplexHilbertPairing_principal_realPlaceIdeleModPow`: under `halg`, the idelic pairing
  of a principal class \(b\) and a class \(a\) supported at \(w\) is the real pairing of
  `unitsModPowMap K ℝ n b` and \(a\) (from `ideleComplexHilbertPairing_principal_singlePlace`).

Let `𝔈 : LatticeDatum P Q E` be a lattice datum of a split pinning `P` over \(K\) and
`pK : P.BaseChange ℝ` a base change of the pinning to \(\mathbb R\). The inputs are:

- `θ : DualGroupPoints (Q.baseChange pK) n →* DualGroupPoints Q n` with `hθ`: \(\theta\) carries
  `dualCentreCharacter (Q.baseChange pK) n ψ` to
  `dualCentreCharacter Q n (latticeQuotientCharacterBaseChange pK Q n ψ)`;
- `ρ : W →* IdelesModPrincipalPow K n` for a group \(W\);
- `τ : RealWeil →* W` with `hρ`: \(\rho(\tau x)\) is the class of
  `realPlaceIdeleModPow hw n (realWeilPowerClass n x)`.

Then:

- `realPlaceLGroupLocalGlobal hw n hζ ε halg 𝔈 pK θ hθ ρ τ hρ` is a homomorphism from
  `RealLGroup n _ (realPlaceRootsCharacter hw n hζ ε) (𝔈.baseChange pK)` to
  `NumberFieldGlobalLGroup 𝔈 n hζ ε ρ`. It is `LatticeDatum.lGroupLocalGlobal` with the local
  pairing `realLGroupPairing`, \(\varphi\) = `realPlaceIdeleModPow hw n`, the two pairing lemmas
  above, \(\zeta_w\) = `dualCentreCharacter (Q.baseChange pK) n` and \(\rho_w\) =
  `realWeilPowerClass n`.
- `realPlaceLGroupLocalGlobal_inl`: on the dual groups (`realLGroupExtension` and
  `numberFieldGlobalLGroupExtension`) it is \(\theta\).
- `realPlaceLGroupLocalGlobal_rightHom`: it covers \(\tau\).
- `realPlaceLGroupLocalGlobal_kerSplitting`: it carries the splitting `realLGroupKerSplitting`
  over the kernel of `realWeilPowerClass n` at \(x\) to the splitting
  `numberFieldGlobalLGroupKerSplitting` over the kernel of \(\rho\) at \(\tau x\).

## Complex places

Let \(w\) be a complex place (`hw : w.IsComplex`), with Mathlib's ring isomorphism
`InfinitePlace.Completion.ringEquivComplexOfIsComplex hw` from \(K_w\) to \(\mathbb C\).

- `complexPlaceRingHom hw : ℂ →+* placeCompletion K (.inr w)` is its inverse.
- `complexPlaceIdeleModPow hw n : UnitsModPow ℂ n →* IdelesModPow K n` is
  \(\mathbb C^\times/\mathbb C^{\times n}\to K_w^\times/K_w^{\times n}\) followed by the
  inclusion at \(w\).
- `placeComplexHilbertPairing_complexPlace`: the local pairing
  `placeComplexHilbertPairing K n hζ ε (.inr w)` is trivial, since
  `infinitePlaceSteinbergSymbol hζ w` is the trivial symbol at a complex place.

Fix any character `εC : rootsOfUnity n ℂ →* ℂˣ`. The pairing `complexLGroupPairing n εC` of
`ComplexLGroup` is trivial as well (`complexLGroupPairing_apply`). Hence:

- `ideleComplexHilbertPairing_complexPlaceIdeleModPow`: the idelic pairing of two classes
  supported at \(w\) is `complexLGroupPairing n εC`;
- `ideleComplexHilbertPairing_principal_complexPlaceIdeleModPow`: for any algebra structure
  `[Algebra K ℂ]`, the idelic pairing of a principal class \(b\) and a class \(a\) supported at
  \(w\) is `complexLGroupPairing n εC (unitsModPowMap K ℂ n b) a`.

Neither statement needs a relation between `εC` and \(\varepsilon\), nor between the algebra
map \(K\to\mathbb C\) and the embeddings of \(w\), because both sides equal \(1\).

With `pK : P.BaseChange ℂ` for any `[Algebra K ℂ]`, inputs \(\theta\), `hθ` and \(\rho\) as in
the real case, and `τ : ComplexWeil →* W` with `hρ`: \(\rho(\tau z)\) is the class of
`complexPlaceIdeleModPow hw n (complexWeilPowerClass n z)`:

- `complexPlaceLGroupLocalGlobal hw n hζ ε εC 𝔈 pK θ hθ ρ τ hρ` is a homomorphism from
  `ComplexLGroup n εC (𝔈.baseChange pK)` to `NumberFieldGlobalLGroup 𝔈 n hζ ε ρ`, again
  `LatticeDatum.lGroupLocalGlobal`, now with the pairing `complexLGroupPairing n εC`,
  \(\varphi\) = `complexPlaceIdeleModPow hw n` and \(\rho_w\) = `complexWeilPowerClass n`;
- `complexPlaceLGroupLocalGlobal_inl`, `complexPlaceLGroupLocalGlobal_rightHom` and
  `complexPlaceLGroupLocalGlobal_kerSplitting`: it is \(\theta\) on the dual groups, covers
  \(\tau\), and carries `complexLGroupKerSplitting` at \(x\) to
  `numberFieldGlobalLGroupKerSplitting` at \(\tau x\);
- `complexPlace_mem_ker`: \(\tau\) takes values in the kernel of \(\rho\), because
  \(\mathbb C^\times/\mathbb C^{\times n}\) is trivial (`complexWeilPowerClass_ker`);
- `complexPlaceLGroupLocalGlobal_splitting`: the image of the splitting
  `complexLGroupSplitting` of the complex L-group over all of \(\mathbb C^\times\) at \(z\) is
  `numberFieldGlobalLGroupKerSplitting` at \(\tau z\).

## Mathematical origin and scope

Gan and Gao, §13, work over a number field \(k\) containing the \(n\)-th roots of unity. In
§13.1 the adelic cover comes with a local cover of degree \(n\) at each place \(v\), whose
coefficients \(\mu_n(k_v)\) are identified with \(\mu_n(k)\). In §13.2 they draw, for each place
\(v\), a commutative diagram from the local L-group extension \({}^LG_v\) over \(W_{k_v}\) to the
global one over \(W_k\). It is the identity on the dual group and lies over the map
\(W_{k_v}\to W_k\). The local L-group is that of §5.2, built from the \(n\)-th Hilbert symbol
of §3.1. At an infinite place, \(k_v\) is \(\mathbb R\) or \(\mathbb C\). This module gives the
homomorphism of that diagram from the Library's `RealLGroup` and `ComplexLGroup`, with the Weil
groups `RealWeil` and `ComplexWeil` and the reciprocity coordinates `realWeilPowerClass` and
`complexWeilPowerClass` (Tate §1.4.3). At a real place the coefficient identification is the one
induced by the real embedding of \(w\) (`realPlaceRootsCharacter`).

At a real place the degree is \(1\) or \(2\), as `RealLGroup` requires. At a complex place
Gan–Gao §3.1 take \(\mu(\mathbb C)\) to be trivial, so in their text the \(n\)-th Hilbert symbol
of \(\mathbb C\) is formed only for \(n=1\). `ComplexLGroup` follows the Library's convention in
`ArchimedeanLGroup` instead: it is formed for every positive \(n\), with the trivial pairing
`complexLGroupPairing`. The local symbol of \(K\) at a complex place used by the idelic pairing,
`infinitePlaceSteinbergSymbol`, is trivial for every \(n\) as well. A number field with a complex
place can contain primitive \(n\)-th roots of unity for \(n>2\), and the module treats every
positive \(n\) at complex places.

The module takes the following as inputs and proves nothing about them:

- the homomorphism \(\theta\) of dual groups with `hθ`. In the source it is the identity, the
  dual group being the same over \(k\) and \(k_v\) for a split group; the module does not
  identify \(\theta\) with the identity of a dual group;
- the group \(W\), the map \(\rho\) and the homomorphism \(\tau\) together with `hρ`. In the
  source \(W\) is the global Weil group \(W_k\), \(\rho\) comes from global class field theory
  and \(\tau\) is the map \(W_{k_v}\to W_k\). The module constructs no global Weil group or
  global reciprocity map and states no compatibility of the archimedean reciprocity coordinates
  `realWeilPowerClass` and `complexWeilPowerClass` with global class field theory.

At a real place the only condition on the algebra structure `[Algebra K ℝ]` is `halg`: its
algebra map is the real embedding of \(w\). At a complex place no condition is imposed on the
algebra structure `[Algebra K ℂ]` or on `εC`. Finite places are not treated in this module, and
neither are function fields: Gan–Gao §13 and the Library's `NumberFieldGlobalLGroup` concern
number fields.

## Sources

- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §3.1, printed
  p. 204 (PDF p. 222), on \(\mu(F)\), with \(\mu(\mathbb C)\) trivial, and the \(n\)-th Hilbert
  symbol. §5.2, printed pp. 213–215 (PDF pp. 231–233), on the local L-group extension. §13.1,
  printed pp. 243–244 (PDF pp. 261–262), on the number field \(k\), the local covers at all
  places and the identification \(\mu_n(k_v)=\mu_n(k)\). §13.2, printed pp. 244–245 (PDF
  pp. 262–263), on the global L-group extension and the diagram for each place.
- John Tate, *Number theoretic background*, in *Automorphic Forms, Representations and
  L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), registered as
  `tate-1979-number-theoretic-background` (retained PDF `Part II.pdf`, SHA-256
  `c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`). §1.4.3, printed p. 6
  (PDF p. 15), on \(W_{\mathbb C}\), \(W_{\mathbb R}\) and their reciprocity maps.

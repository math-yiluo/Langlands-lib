# Base change of a Brylinski–Deligne lattice datum

The module `Langlands.Covering.BrylinskiDeligne.LatticeDatumBaseChange` carries a lattice datum
`(Q, 𝓔, f)` (`LatticeDatum p Q E`) of a split pinning `p` over a field `k` to a lattice datum of
a base change `pK : p.BaseChange K` of the pinning along a field extension `K / k`. It then
carries the abelian lattice extension (5.1) of Gan–Gao, built in `SecondTwistLattice`, to the
corresponding extension of the base-changed datum. The module contains definitions and the
facts needed to build them. It proves no theorem about the base-changed Brylinski–Deligne
extension of `G_K` itself (see the last section).

Throughout, `Y` and `Y'` are the cocharacter lattices of the pinned tori of `p` and of
`pK.pinning`, and `Y ≃ Y'` is the identification `pK.cocharacterEquiv` of the module
`SplitCoverTorusBaseChange`. That module also gives `pK.corootLatticeEquiv : Y_sc ≃ Y'_sc`,
which carries simple coroots to simple coroots through `pK.simpleEquiv`, and the base-changed form
`Q.baseChange pK = Q ∘ (Y ≃ Y')⁻¹`. No hypothesis on `k`, on `K` or on the extension is used.

## The base-changed lattice datum

- `unitsAlgebraMapCenter k K` is the homomorphism `kˣ → Kˣ` with values in the centre of `Kˣ`.
  `baseChangeCocharacterHom`, `baseChangeCocharacterInvHom` and `baseChangeCorootHom` are the
  lattice identifications `Y → Y'`, `Y' → Y` and `Y_sc → Y'_sc`, written as homomorphisms of
  multiplicative groups.
- `simplyConnectedBaseChange pK Q` is the homomorphism `E_{Q_sc} → E_{Q_K,sc}` between the
  rigidified extensions of the coroot lattices (`SimplyConnectedLatticeExtension`). It is
  `kˣ → Kˣ` on the coefficients (`simplyConnectedBaseChange_inl`), and it sends the
  distinguished lift `s(α^∨)` of each simple coroot of `p` to the distinguished lift of the
  corresponding simple coroot of the base-changed pinning
  (`simplyConnectedBaseChange_simpleCorootLift`). The universal property `rigidifiedCorootLift`
  gives the homomorphism. The required commutator relation
  (`simplyConnectedBaseChange_commutator`) holds because the restricted polarizations agree
  under `Y_sc ≃ Y'_sc` (`corootPolarization_baseChange`). The homomorphism lies over
  `Y_sc ≃ Y'_sc` (`rightHom_simplyConnectedBaseChange`).
- `LatticeDatum.unitsPushout K` is the push-out `Kˣ → 𝓔 ⊔_{kˣ} Kˣ → Y` of the extension of the
  datum along `kˣ → Kˣ`, built with `centralPushoutExtension`. Its commutator is the image of
  `(-1)^{B_Q(x̄, ȳ)}` in `Kˣ` (`unitsPushout_commutator`). `BaseChangeCarrier` and
  `baseChangeExtension` pull this push-out back along `Y' ≃ Y`, so the result is an extension
  `Kˣ → 𝓔_K → Y'`. It is central (`baseChangeExtension_central`), and its commutator is the image
  of `(-1)^{B_{Q_K}(x̄, ȳ)}` (`baseChangeExtension_commutator`), since
  `B_{Q_K}(y, z) = B_Q(y, z)` under `Y ≃ Y'` (`polarization_baseChange_cocharacterEquiv`).
- `LatticeDatum.baseChangeHom` is the homomorphism `𝓔 → 𝓔_K`, `e ↦ ([e], image of ē in Y')`. It
  is `kˣ → Kˣ` on the kernels (`baseChangeHom_inl`) and lies over `Y ≃ Y'`
  (`baseChangeExtension_rightHom_baseChangeHom`). `corootPullbackBaseChange` is the induced
  homomorphism `q^*𝓔 → q^*𝓔_K` of the pullbacks to the coroot lattices, built with
  `pullbackMap`.
- The comparison of the new datum is fixed by its values at the distinguished lifts of the
  simple coroots of `pK.pinning`. For the simple coroot `i`, `baseChangeCorootPoint` is the image
  under `q^*𝓔 → q^*𝓔_K` of `f(s(α^∨))`, where `α^∨` is the simple coroot `pK.simpleEquiv i`
  of `p`. These points satisfy the commutator relations of `E_{Q_K,sc}`
  (`baseChangeCorootPoint_commutator`), so `rigidifiedCorootLift` gives
  `baseChangeComparisonHom`. It is the identity on `Kˣ` and lies over the identity of `Y'_sc`
  (`rightHom_comp_baseChangeComparisonHom`), so `GroupExtension.Equiv.ofMonoidHom` makes it an
  equivalence of extensions.
- `LatticeDatum.baseChange pK` is the lattice datum `(Q_K, 𝓔_K, f_K)` of `pK.pinning`, of type
  `LatticeDatum pK.pinning (Q.baseChange pK) (𝔈.BaseChangeCarrier pK)`. The comparisons commute
  with the base-change homomorphisms: `f_K ∘ (E_{Q_sc} → E_{Q_K,sc}) = (q^*𝓔 → q^*𝓔_K) ∘ f`
  (`baseChange_comparison_simplyConnectedBaseChange`). The proof compares both sides on the
  coefficients and on the distinguished lifts (`baseChange_comparison_simpleCorootLift`) with
  `rigidifiedCoroot_hom_ext`.

## The lattices of the second twist

Fix a natural number `n`; from the modified coroots on, `n` is positive (`[NeZero n]`).

- `unitsModPowMap k K n` is the homomorphism `kˣ/kˣⁿ → Kˣ/Kˣⁿ` induced by `kˣ → Kˣ`
  (`unitsModPowMap_mk`). It is well defined by `unitsPow_le_unitsPowIn`.
- `Y ≃ Y'` preserves the congruence `B_Q(y, z) ∈ nℤ` for all `z`
  (`cocharacterEquiv_mem_congruenceLattice_iff`). It therefore carries `Y_{Q,n}` onto
  `Y'_{Q_K,n}` (`map_congruenceLattice`), which gives the identification
  `congruenceLatticeBaseChange : Y_{Q,n} ≃ Y'_{Q_K,n}`.
- The scale `n_α = n / gcd(n, Q(α^∨))` of a coroot of `pK.pinning` equals the scale of the
  corresponding coroot of `p`, because `Q_K` takes the same value at the two coroots
  (`corootScale_baseChange`, `modifiedCorootScale_baseChange`). Hence
  `Y_{Q,n} ≃ Y'_{Q_K,n}` carries the modified coroot `n_α α^∨` of `p` to the modified coroot of
  `pK.pinning` with the same root index under `pK.indexEquiv`
  (`congruenceLatticeBaseChange_modifiedCoroot`). It carries `Y^sc_{Q,n}` onto
  `Y'^sc_{Q_K,n}` (`map_modifiedCorootLattice`) and the basis of modified simple coroots to the
  corresponding basis (`modifiedCorootLatticeBaseChange_modifiedSimpleCorootBasis`).
- `modifiedCorootLatticeBaseChange` and `latticeQuotientBaseChange` are the resulting
  identifications `Y^sc_{Q,n} ≃ Y'^sc_{Q_K,n}` and
  `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}`. The `…Hom` variants are the same maps written
  as homomorphisms of multiplicative groups. `modifiedCorootQuotientHom_congruenceLatticeBaseChangeHom`
  says that the quotient maps commute with the identifications.
- The signed lift `s_{Q_sc}(α_{Q,n}^∨) = s(α^∨)^{n_α}(-1)^{Q(α^∨) C(n_α, 2)}` of
  `modifiedSimpleCorootLift` goes to the signed lift for the base-changed pinning and form
  (`simplyConnectedBaseChange_modifiedSimpleCorootLift`). Both the scale and the sign exponent
  are preserved.

## The lattice extension (5.1)

- `LatticeDatum.congruencePullbackBaseChange` is the homomorphism of the pullbacks of `𝓔` and
  `𝓔_K` to `Y_{Q,n}` and `Y'_{Q_K,n}`, built with `pullbackMap`. It is `kˣ → Kˣ` on the
  coefficients (`congruencePullbackBaseChange_inl`). It carries the point over each modified
  simple coroot of `p` (`modifiedSimpleCorootPoint`) to the corresponding point of the
  base-changed datum (`congruencePullbackBaseChange_modifiedSimpleCorootPoint`). This follows
  from the previous item and from the commutation of the comparisons with the base-change
  homomorphisms.
- `LatticeDatum.congruenceExtensionBaseChange` is the induced homomorphism `E_{Q,n} → E_{Q_K,n}`
  of the push-outs along `kˣ → kˣ/kˣⁿ` and `Kˣ → Kˣ/Kˣⁿ`, built with `centralPushoutMap`. It is
  `kˣ/kˣⁿ → Kˣ/Kˣⁿ` on the kernels (`congruenceExtensionBaseChange_inl`) and lies over
  `Y_{Q,n} ≃ Y'_{Q_K,n}` (`rightHom_congruenceExtensionBaseChange`). It carries the splitting
  `s_f` over `Y^sc_{Q,n}` to the splitting `s_{f_K}` composed with
  `Y^sc_{Q,n} ≃ Y'^sc_{Q_K,n}` (`congruenceExtensionBaseChange_comp_congruenceSplitting`). The
  proof checks this on the basis of modified simple coroots with
  `multiplicative_hom_ext_basis`.
- `LatticeDatum.secondTwistLatticeBaseChange` is the induced homomorphism of the quotients
  `E_{Q,n}/s_f(Y^sc_{Q,n}) → E_{Q_K,n}/s_{f_K}(Y'^sc_{Q_K,n})`. It is the homomorphism between
  the groups of the extensions (5.1), `secondTwistLatticeExtension`, of the two data. On the
  kernels it is `kˣ/kˣⁿ → Kˣ/Kˣⁿ` (`secondTwistLatticeBaseChange_inl`), and it lies over
  `Y_{Q,n}/Y^sc_{Q,n} ≃ Y'_{Q_K,n}/Y'^sc_{Q_K,n}` (`rightHom_secondTwistLatticeBaseChange`).

## Mathematical origin and scope

Brylinski–Deligne §6.1 considers a split reductive group scheme `G`, with a split maximal torus
`T`, over a base `S` that is regular of finite type over a field. For such `G`, Theorem 6.2
classifies the multiplicative `K₂`-torsors on `G` by triples `(Q, 𝓔, φ)`. Here `Q` is a
Weyl-invariant quadratic form on `Y`, and `𝓔` is a central extension of sheaves on `S` of `Y`
by `O_S^×` obeying (3.11.1). The morphism `φ : 𝓔_sc → 𝓔` starts from the central extension
(6.1.1) of `Y_sc` determined by the restriction of `Q` to `Y_sc`, and it makes the diagram (6.1.2)
commute. The triple of a torsor is obtained by restricting the torsor to `T` and pulling it back
to `G_sc`. The Introduction (printed p. 6) announces that the paper determines the functoriality
of these extensions in `G` and in the field `k`. The case used here is `S = Spec k` for a field
`k`. For a field extension `K / k`, the base change of `G` is split reductive over `Spec K`, which
is again regular of finite type over a field. Restriction to `T` and pullback to `G_sc` commute
with this extension of scalars. This is why one expects the triple of the base-changed torsor to
be obtained from `(Q, 𝓔, φ)` by extension of scalars; the module does not prove it. Over a field
`k`, take the extension of the constant sheaf `Y` by `G_m`. Its sequences of `k`-points and of
`K`-points are exact, because the Picard group of a field is trivial. The map from `k`-points to
`K`-points is `kˣ → Kˣ` on the kernels and the identity on `Y`. So the `K`-points form the
push-out of the `k`-points along `kˣ → Kˣ`, and the definition of `𝓔_K` is this push-out. The
comparison `f_K` is the image of `f`, written in the explicit model
`SimplyConnectedLatticeExtension` of `E_{Q_sc}`. That model is attached to each pinning, so the
image is transported along `simplyConnectedBaseChange`. The module defines this construction
only. It does not prove that `LatticeDatum.baseChange` is the lattice datum of the base change to
`K` of a Brylinski–Deligne extension of `G` over `k`, and it makes no claim about covers, topology
or local fields.

Maps of this kind occur in two places in Gan–Gao. In §13.2 the global L-group over a global
field `k` and the local L-groups over its completions `k_v` use the same lattices `Y_{Q,n}` and
`Y^sc_{Q,n}`; the global extension `E₂` is built from the sequence
`kˣ/kˣⁿ → E_{Q,n}/s_f(Y^sc_{Q,n}) → Y_{Q,n}/Y^sc_{Q,n}`, and the local one at `v` from the
sequence (5.1) of the completion, with kernel `k_vˣ/k_vˣⁿ`.

§14 returns to the local setting. In §14.1, `F` is a local field, `n` is a positive integer with
`|μ_n(F)| = n`, and `K` is a Galois extension of `F`. §14.2 discusses the covering split torus
`T` in `Mp₂`. For this torus, §14.3 recalls that the L-group of `T_F` is the Baer sum
`E₁ + E₂` of two extensions of `Fˣ/Fˣⁿ` by the dual torus `T^∨`, pulled back along
`W_F → Fˣ → Fˣ/Fˣⁿ`. It then states that the construction of `E₂` is functorial with respect
to base change. The diagram it displays maps `T^∨ ≅ ℂˣ → E_{2,K} → Kˣ` to
`T^∨ ≅ ℂˣ → E_{2,F} → Fˣ`. The map is the identity on `T^∨` and the norm `N_{K/F} : Kˣ → Fˣ`
on the bases. These bases are the full unit groups, not the power-class groups of (5.1).

The relation with (5.1) goes as follows. Applying `Hom(−, ℂˣ)` to (5.1) gives the extension
(5.2) of `Hom(Fˣ/Fˣⁿ, ℂˣ)` by `Z(G^∨)`, which is `T^∨` for a torus. Gan–Gao identify
`Hom(Fˣ/Fˣⁿ, ℂˣ)` with `Fˣ/Fˣⁿ` by the `n`-th Hilbert symbol, sending `a` to the character
`b ↦ (b, a)_n`. Through this identification and the pullback along `Fˣ → Fˣ/Fˣⁿ`, (5.2) gives an
extension of `Fˣ` by `T^∨`, and similarly for `K`. This explains the full unit groups in the
diagram of §14.3. `Hom(−, ℂˣ)` reverses arrows, so it carries a map of the sequences (5.1) from
`F` to `K` to a map from the `K`-extension to the `F`-extension. Under the two Hilbert-symbol
identifications, the dual `Hom(Kˣ/Kˣⁿ, ℂˣ) → Hom(Fˣ/Fˣⁿ, ℂˣ)` of `Fˣ/Fˣⁿ → Kˣ/Kˣⁿ` becomes the
map `Kˣ/Kˣⁿ → Fˣ/Fˣⁿ` induced by the norm. This follows from the identity
`(a, N_{K/F} b)_F = (a, b)_K` for `a ∈ Fˣ` and `b ∈ Kˣ`, a standard property of Hilbert symbols.
§14.2 uses its quadratic case. `secondTwistLatticeBaseChange` is the map of the sequences (5.1)
from `k` to `K`, written with an explicit identification of the cocharacter lattices of the two
pinnings. It is defined for any field extension `K / k`. The module does not apply
`Hom(−, ℂˣ)` to it, does not use Hilbert symbols or norms, and does not pull back to the unit
groups.

## Sources

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by `K₂`*, Publ. Math.
  IHÉS 94 (2001), registered as `brylinski-deligne-2001-central-extensions` (retained PDF SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`). Introduction, printed
  p. 6 (PDF p. 2), on functoriality in `G` and `k`. §6.1 and Theorem 6.2, printed pp. 49–51
  (PDF pp. 45–47), on the triples `(Q, 𝓔, φ)` classifying multiplicative `K₂`-torsors on a split
  reductive `G` over a base `S` regular of finite type over a field. §11.1
  with (11.1.4) and (11.1.5) (printed p. 73, PDF p. 69) and (11.1.8) (printed p. 74, PDF
  p. 70), on the signed lifts.
- W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  Astérisque 398 (2018), registered as `gan-gao-2018-langlands-weissman-program` (retained PDF
  SHA-256 `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`). §2.4–2.5,
  printed pp. 197–199 (PDF pp. 215–217), on `E_{Q_sc}` and the triples. §5.1–5.2, printed
  pp. 212–215 (PDF pp. 230–233), on `Y_{Q,n}`, `Y^sc_{Q,n}`, the splitting `s_f` and the sequence
  (5.1); (5.2), printed p. 215 (PDF p. 233), on the characters of (5.1) and the Hilbert-symbol
  identification. §13.2, printed pp. 244–245 (PDF pp. 262–263), on the global L-group and the
  local ones. §14.1–14.3, printed pp. 249–250 (PDF pp. 267–268), on base change for a Galois
  extension of local fields: the covering split torus in `Mp₂` and the functoriality of `E₂`
  over the norm.

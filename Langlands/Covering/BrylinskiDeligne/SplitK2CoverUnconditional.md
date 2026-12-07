# Pull-backs, Steinberg kernels and integral splittings of presented K₂ covers, without hypotheses

Module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverUnconditional`.

## Purpose

Four Library modules derive consequences of the presentation of the central
extension of the points of a split reductive group by \(K_2\) from
propositions that they take as hypotheses:

- `SplitK2CoverPullback` proves `SteinbergTorusCover.nonempty_pullbackEquiv`
  and `SteinbergTorusCover.exists_pullbackHom` from the uniqueness proposition
  `SteinbergTorusCoverUniqueStatement`;
- `SplitK2CoverSteinbergBaseChange` proves `SteinbergTorusCover.steinbergHom_ker`
  from `SteinbergTorusCoverUniqueStatement` and
  `SplitPinning.DerivedCoverRootEquivarianceStatement`;
- `LocalSplitCoverIntegral` proves `nonempty_integralSplitting_of_dvd` from
  `IntegralSplittingStatement`, and `nonempty_integralSplitting_of_free` from
  `IntegralSplittingStatement` and `CompatibleCharacterExistsStatement`;
- `LocalSplitCoverIntegralLift` proves
  `comap_inl_integralLift_eq_bot_of_integralSplitting` and
  `comap_inl_integralLift_eq_bot_of_eta_mem_ker` from
  `IntegralSplittingStatement`.

The Library proves these four propositions: `steinbergTorusCoverUnique`
(module `SplitK2CoverUniquenessProof`),
`SplitPinning.derivedCoverRootEquivariance` (module
`Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof`),
`integralSplittingStatement` (module
`LocalSplitCoverIntegralSplittingStatementProof`) and
`compatibleCharacterExists` (module `CompatibleCharacterExistsProof`). This
module applies the conditional theorems to these proofs, so that its theorems
have no hypothesis beyond their setting. It adds no new mathematics. It makes
one definition, the homomorphism of covers `liftMap` chosen from one of these
theorems; its properties and uniqueness are immediate, and every other proof
is a single application.

## Functoriality of the cover along homomorphisms of split groups

Namespace `Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SteinbergTorusCover`.
The setting is that of the comparison section of `SplitK2CoverPullback`: a
field \(k\); split reductive groups \(G\) and \(G'\) over \(k\) with split
pinnings, simply connected derived covers with compatible pinnings, Chevalley
Lie data and Chevalley models `M`, `M'`; Weyl-invariant quadratic forms and
bisector data \(\delta = (D, \eta)\) and \(\delta' = (D', \eta')\); a cover
`S : SteinbergTorusCover q M δ E` of \(G(k)\); a root-compatible homomorphism
`Φ : RootCompatibleHom q' q M' M`, that is, a homomorphism
\(\varphi : G' \to G\) with a compatible map \(e : Y' \to Y\) of cocharacter
lattices and a compatible homomorphism of full Steinberg groups; conditions
`hD` (\(D(e y, e z) = D'(y, z)\)) and `hη` (\(\eta'\) and \(\eta\) agree on
matched simple coroots); and a cover `S' : SteinbergTorusCover q' M' δ' E'`
of \(G'(k)\).

- `nonempty_equiv_pullbackExtension`: `S'.extension` is equivalent, as an
  extension of \(G'(k)\) by \(K_2(k)\), to
  `pullbackExtension S.extension (rationalPoints.map Φ.hom)`, the pull-back of
  the extension of \(G(k)\) along \(\varphi(k)\). Proof:
  `S.nonempty_pullbackEquiv Φ hD hη S' steinbergTorusCoverUnique`.
- `exists_hom_lift_map`: there is a homomorphism \(f : E' \to E\) with
  \(p(f(x)) = \varphi(k)(p'(x))\) for the projections \(p\), \(p'\) to the
  groups of points, equal to the identity on \(K_2(k)\), sending
  `S'.steinbergHom g` to `S.steinbergHom (Φ.steinbergHom g)` and
  `S'.torusHom e` to `S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e)`.
  Proof: `S.exists_pullbackHom Φ hD hη S' steinbergTorusCoverUnique`.
- `liftMap` (a noncomputable definition, written `S.liftMap Φ hD hη S'`): the
  homomorphism \(E' \to E\) of covers over \(\varphi(k)\), defined as the
  homomorphism chosen (`Classical.choose`) from `exists_hom_lift_map`. Its four
  properties are the four conjuncts of that theorem, extracted by
  `Classical.choose_spec`:
  - `rightHom_liftMap`: \(p(\mathrm{liftMap}(x)) = \varphi(k)(p'(x))\), that
    is, `S.extension.rightHom (S.liftMap Φ hD hη S' x) =
    rationalPoints.map Φ.hom (S'.extension.rightHom x)`;
  - `liftMap_inl`: `liftMap` is the identity on \(K_2(k)\), sending
    `S'.extension.inl b` to `S.extension.inl b`;
  - `liftMap_steinbergHom`: `liftMap` sends `S'.steinbergHom g` to
    `S.steinbergHom (Φ.steinbergHom g)`;
  - `liftMap_torusHom`: `liftMap` sends `S'.torusHom e` to
    `S.torusHom (bisectorCoverMap Φ.cocharacterMap hD e)`.
- `eq_liftMap`: every homomorphism \(f : E' \to E\) satisfying the
  compatibilities `hs` (with `steinbergHom`, as in `liftMap_steinbergHom`) and
  `ht` (with `torusHom`, as in `liftMap_torusHom`) equals `liftMap`. Proof:
  `SteinbergTorusCover.hom_ext S'` (module `SplitK2CoverUniquenessStatement`:
  two homomorphisms out of \(E'\) that agree on the images of the full
  Steinberg group and of the bisector cover of the torus are equal, since
  every element of \(E'\) is a product of two such images), applied with
  `hs`, `ht`, `liftMap_steinbergHom` and `liftMap_torusHom`. Hence the
  homomorphism of `exists_hom_lift_map` is unique: every homomorphism with its
  properties is `liftMap`.

The universe levels are those required by the conditional theorems: the
uniqueness proposition is used at `SteinbergTorusCoverUniqueStatement.{u, w, max u v}`,
which `steinbergTorusCoverUnique` provides since it is universe-polymorphic.

## The cover on the kernel of the full Steinberg group

Namespace `Langlands.Covering.BrylinskiDeligne.SplitK2Cover.SteinbergTorusCover`,
in the setting of the section `Kernel` of `SplitK2CoverSteinbergBaseChange`:
a field \(k\), a split pinned group \(G\) with a simply connected derived
cover \(C \to D \to G\), a compatible pinning `q`, a Chevalley model `M` and a
Weyl-invariant quadratic form \(Q\). Full kernel data
`KD : FullKernelData q M Q` consist of the universality of the projection
\(\mathrm{St} \to C(k)\) of the full Steinberg group, a homomorphism
`KD.symbol` from its kernel to \(K_2(k)\) sending the torus defect
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) of every root to
\(\{a, b\}^{Q(\alpha^\vee)}\), and the injectivity of the projection from the
torus-defect quotient.

- `steinbergHom_ker_eq_symbol KD S z`: for full kernel data `KD`, every cover
  `S : SteinbergTorusCover q M δ E` on a group `E : Type w` and every element
  `z` of the kernel of \(\mathrm{St} \to C(k)\),
  `S.steinbergHom z = S.extension.inl (KD.symbol z)`: the cover sends `z` to
  the image of its symbol in \(K_2(k)\). Proof:
  `SteinbergTorusCover.steinbergHom_ker` with `steinbergTorusCoverUnique` (at
  the universes `u`, `u`, `w`) and `SplitPinning.derivedCoverRootEquivariance`.
  Full kernel data exist when the field satisfies Steinberg's condition
  `SteinbergFieldCondition q`: `SplitK2Cover.nonempty_fullKernelData` gives
  them from the statements on the full Steinberg group, which the Library
  proves (`pinnedFullSteinbergPresentation`, `pinnedFullSteinbergUniversal`,
  `pinnedFullSteinbergKernelSymbol`). The theorem itself assumes nothing about
  the field; it applies to whatever kernel data are given.

## Splittings over the integral subgroup of a local field

Namespace `Langlands.Covering.BrylinskiDeligne.LocalSplitCover`. The setting
is that of `LocalSplitCoverIntegral`: a nonarchimedean local field \(F\), an
integer \(n \ge 1\) with a primitive \(n\)-th root of unity in \(F\) (`hζ`),
a split pinned group over \(F\) with the data of its simply connected derived
cover, a bisector datum \(\delta = (D, \eta)\) and a cover
`S : SteinbergTorusCover q M δ E`; `IntegralSplitting hζ S` is the set of
homomorphic sections of the push-out of the cover to \(\mu_n(F)\) over the
integral subgroup \(K\). The hypothesis `hn : (n : 𝓀[F]) ≠ 0` says that \(n\)
is invertible in the residue field (the tame case).

- `IntegralSplitting.compatibleCharacter_bijective hn`: the map
  `IntegralSplitting.compatibleCharacter hn`, sending a splitting over \(K\) to
  its character on \(T(\mathcal O)\), is a bijection onto the compatible
  characters. Proof: `integralSplittingStatement hζ hn S`.
- `nonempty_integralSplitting_of_orderDvd hζ S hn hdvd`: if \(n\) divides
  the valuation of \(\eta(\alpha^\vee)\) for every simple coroot
  \(\alpha^\vee\) (`hdvd`), the cover splits over \(K\). Proof:
  `nonempty_integralSplitting_of_dvd` with `integralSplittingStatement`.
- `nonempty_integralSplitting_of_freeQuotient hζ S hn hfree`: if
  \(Y / Y^{\mathrm{sc}}\) is a free \(\mathbb Z\)-module
  (`Module.Free ℤ (cocharacterLattice p.torus ⧸ CorootLattice p)`), the cover
  splits over \(K\). Proof: `nonempty_integralSplitting_of_free` with
  `integralSplittingStatement` and `compatibleCharacterExists`.

The two remaining theorems of this section concern the push-out
`SplitK2CoverPushout.extension S s` of the cover along a Steinberg symbol `s`
with values in a commutative group `A : Type w`, with an injective
homomorphism \(\theta : A \to \mu_n(F)\) such that \(\theta(s(a, b))\) is the
Hilbert symbol of `hζ` (`hθ`, `hθinj`). For a
subring \(O\) of the integers of \(F\) (`hO`) and a subgroup \(U\) of
\(F^\times\) of units of order zero (`hU`), the integral subgroup is the
subgroup of the push-out generated by the root lifts
`SplitK2CoverPushout.rootLift S s α t` with \(t \in O\) and the image under
`SplitK2CoverPushout.torusLift S s` of
`unitLift p.isSplitTorus δ.bisector.form s.toPairing U` (module
`TorusCoverMaps`): the image, under the distinguished section of the torus
cover attached to \(s\), of the subgroup of \(T(F)\) generated by the
cocharacter values \(y(u)\), \(u \in U\), when \(s\) is trivial on pairs of
elements of \(U\), and the full preimage of that subgroup otherwise. Each
theorem says that its preimage under the inclusion of \(A\) is trivial.

- `comap_inl_integralLift_eq_bot_of_orderDvd hζ S hθ hn hθinj hdvd hO hU`:
  the conclusion holds when \(n\) divides the valuation of
  \(\eta(\alpha^\vee)\) at every simple coroot (`hdvd`). Proof:
  `comap_inl_integralLift_eq_bot_of_integralSplitting` with
  `integralSplittingStatement`.
- `comap_inl_integralLift_eq_bot_of_etaOrderZero hζ S hθ hn hθinj hη hO hU`:
  the conclusion holds when \(\eta(\alpha^\vee)\) has valuation zero at every
  simple coroot (`hη`). Proof: `comap_inl_integralLift_eq_bot_of_eta_mem_ker`
  with `integralSplittingStatement`.

## Mathematical origin

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), 187–275, registered as
`gan-gao-2018-langlands-weissman-program` (PDF page of the volume = printed
page + 18):

- §2.4–§2.6, printed pp. 197–201 (PDF pp. 215–219), describe the cover of a
  split group by a bisector datum; §5.5, printed p. 216 (PDF p. 234),
  restricts a cover to a Levi subgroup, with bisector data
  \((D, \eta|_{Y_M^{\mathrm{sc}}})\). The theorems on pull-backs above, and
  the homomorphism of covers `liftMap` with its uniqueness, are the form of
  this functoriality for root-compatible homomorphisms; the
  module `SplitK2CoverPullback` explains which Levi subgroups give such
  homomorphisms.
- Theorem 4.2, printed p. 211 (PDF p. 229), states for the degree
  \(n = \#\kappa^\times\) that the cover splits over \(K\) when
  \(Y / Y^{\mathrm{sc}}\) is free or when \(\eta\) takes values in
  \(\mathcal O_F^\times\). The paragraph after it passes to every \(n\) prime
  to the residue characteristic, the degree \(n\) cover being a push-out of
  the one of degree \(\#\kappa^\times\), and states that the cover splits over
  \(K\) whenever \(\eta\) takes values in
  \(\mathcal O^\times \cdot F^{\times n}\).
  `nonempty_integralSplitting_of_freeQuotient` is the first case, for every
  tame \(n\). `nonempty_integralSplitting_of_orderDvd` is the second: an
  element of \(F^\times\) lies in \(\mathcal O^\times \cdot F^{\times n}\)
  exactly when \(n\) divides its valuation, and \(\eta\), a homomorphism on
  \(Y^{\mathrm{sc}}\), takes values in this subgroup exactly when it does so at
  the simple coroots. The group \(K\) is that of Gan–Gao §4, printed p. 207
  (PDF p. 225): the subgroup generated by the \(x_\alpha(t)\),
  \(t \in \mathcal O\), and by \(T(\mathcal O)\). Gan and Gao also identify
  it with \(G(\mathcal O)\) for a smooth reductive model over \(\mathcal O\),
  which is not used here. The bijection with compatible characters
  (`IntegralSplitting.compatibleCharacter_bijective`) is the Library's
  formulation of `IntegralSplittingStatement`, derived in
  `LocalSplitCoverIntegral` from Proposition 4.1 (printed p. 209, PDF p. 227)
  and §9.1 (printed p. 228, PDF p. 246); it is not a statement of the source.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), registered as
`brylinski-deligne-2001-central-extensions`: the introduction, printed p. 6
(PDF p. 2), says that the classification of central extensions of \(G\) by
\(K_2\) determines their functoriality in \(G\). In §11.1,
(11.1.4)–(11.1.5), printed p. 73 (PDF p. 69), for \(G \cong SL(2)\) with
split maximal torus \(T\) and positive coroot \(\alpha^\vee\), Steinberg's
cocycle on \(T\), defined by \(s(h_1)s(h_2) = s(h_1h_2)\,c(h_1, h_2)\) for the
section \(s = s[n]\) over \(T\) attached to an element \(n\) of
\(N(T) - T\), is
\(c(\alpha^\vee(a), \alpha^\vee(b)) = Q(\alpha^\vee)\{a, b\}\) in additive
notation. Applied to the rank-one subgroup of each root, this is the value
\(\{a, b\}^{Q(\alpha^\vee)}\) of the symbol on torus defects
(`FullKernelData.symbol_torusDefect`), which `steinbergHom_ker_eq_symbol`
transports to every cover. In §10.7, printed pp. 71–72 (PDF pp. 67–68), for
\(\mu_v\) of order prime to the residue characteristic, \(K_2(\mathcal O_v)\)
maps trivially to \(\mu_v\), which gives a lifting of \(G(\mathcal O_v)\) to
the local cover meeting \(\mu_v\) trivially.
`comap_inl_integralLift_eq_bot_of_orderDvd` and
`comap_inl_integralLift_eq_bot_of_etaOrderZero` are the Library's form of
this lifting, with \(G(\mathcal O_v)\) replaced by the subgroup generated by
integral root lifts and lifts of unit values, as explained in the module
`LocalSplitCoverIntegralLift`, and with the sufficient conditions on
\(\eta\) of the splitting theorems above.

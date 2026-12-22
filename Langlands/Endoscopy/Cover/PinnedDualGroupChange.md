# Changing the pinning of a pinned complex dual group

This module compares two pinned dual groups `D : PinnedDualGroup P b L` and
`D' : PinnedDualGroup P b' L` realized in the same matrix L-group `L`, possibly with different
bases `b` and `b'` of the root pairing `P`. It gives a criterion, the structure
`PinnedDualGroup.IsTransport`, under which the derived matrix data of `D` and `D'` satisfy
`Cover.RelatedPinnings`. It also states, as the separate Prop
`PinnedDualGroup.SplittingConjugacyStatement`, that such a transport exists, with a conjugator
fixed by a common Weil section. This module does not prove that statement.

## Source

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6.1 and
§2.6.2, p. 19 of the retained PDF (`langlands-shelstad-1987-definition-transfer-factors`).

* §2.6.1 replaces the Γ-splitting `(B̂, T̂, {X_{α^∨}})` of `Ĝ` by a conjugate one
  `(B̂^g, T̂^g, {X^g_{α^∨}})`. Citing Kottwitz, it states that `g ∈ Ĝ` may be taken Γ-invariant.
  Then the admissible embedding `ξ` changes to `Int g⁻¹ ∘ ξ`.
* §2.6.2 replaces the Borel subgroup `B ⊇ T` of `G` by `vBv⁻¹` with `v ∈ Norm(T, G)`. The
  element `μ ∈ Ω(Ĝ, T̂)` is the transport of `Int v|_T` to `T̂`. Lemma 2.6.A shows that the new
  embedding is `Int g⁻¹ ∘ ξ` with `g ∈ Norm(T̂, Ĝ)` acting on `T̂` as `μ`.

In this module, the Weyl element `ω : P.weylGroup` plays the role of LS's `μ`. It acts on
`SplitDual F K T = Hom(Y, ℂ^×)` by `weylOnDual P ω` and on the root indices by
`P.weylGroupToPerm ω`. The change of the Borel subgroup of `G` appears as the change from the
base `b` to the base `b'`.

## Transport of pinnings of group schemes

These results, in the namespace `Langlands.GroupScheme`, hold for an isomorphism
`θ : p.Iso q` of split pinnings `p` of `G` and `q` of `H` over a field `k`.

* `characterValues_map_groupHom`: for a morphism of tori `e : S ⟶ S'`, the value of a
  character `χ` of `S'` at the image of a rational point `x` of `S` is the value of `e ≫ χ` at
  `x`.
* `SplitPinning.Iso.simpleIndex θ a`: the simple root of `q` matched with the simple root `a`
  of `p`. Its value is `θ.indexEquiv a` (`simpleIndex_val`).
* `SplitPinning.Iso.charValue_root`: the matched root of `q`, evaluated at a torus point, is
  the root of `p` at the image of that point under the inverse torus isomorphism.
* `SplitPinning.Iso.inclusion_eq` and `SplitPinning.Iso.map_inclusion`: `θ` intertwines the
  torus inclusions, as morphisms and on rational points.
* `SplitPinning.Iso.mapNormalized θ x`: a normalized root parametrization `x` of a simple root
  `a` of `p`, followed by `θ`, is a normalized root parametrization of `θ.simpleIndex a`. Each
  field transports: the root subgroup it represents (`RelativeRoot.subgroup_comap_of_transport`),
  the closed immersion, the equivariance under the torus (through `charValue_root`), and the
  derivative at the identity, which is the pinning vector (`θ.rootVector_eq`).
* `SplitPinning.Iso.normalizedSimpleRootParametrizations_hom`: normalized root
  parametrizations of a simple root are unique, so the chosen one of `q` at `θ.simpleIndex a` is
  the chosen one of `p` at `a` followed by `θ`.
* `SplitPinning.Iso.map_rationalPoint`: on rational points, `θ` carries the point
  `x_a(c)` of the chosen parametrization of `a` to the point `x_{θ a}(c)` of the matched simple
  root.

## The criterion `IsTransport`

Let `g : L.dual`, `ω : P.weylGroup` and `φ : D'.pinning.Iso D.pinning`, an isomorphism of
pinned group schemes from the group of `D'` to the group of `D`. The Prop
`PinnedDualGroup.IsTransport D D' g ω φ` has two fields.

* `matrix_eq`: for every complex point `h` of the group of `D'`,
  `D'.matrix h = g · D.matrix (φ h) · g⁻¹`. In matrix terms, `D'` is the conjugate of `D` by
  `g`, along `φ`.
* `datum_eq`: for every character `χ` of the torus of `D`,
  `D'.datum (χ ∘ φ_T) = ω · D.datum χ` in `Y`, where `φ_T` is the torus isomorphism of `φ` and
  `ω` acts on `Y` by its coweight map. The two identifications of the dual tori with the dual
  root datum of `P` differ by `ω`.

From a transport `h : IsTransport D D' g ω φ` the module proves:

* `IsTransport.torusPoint_eq`: `φ_T (D'.torusPoint t) = D.torusPoint (weylOnDual P ω t)`.
  Both sides have the same character values, by `datum_eq`, and characters separate the points
  of the split torus (`IsSplitTorus.eq_of_characterValues_eq`).
* `IsTransport.indexEquiv_eq`: the root index matchings satisfy
  `D.datum.indexEquiv (φ.indexEquiv a) = P.weylGroupToPerm ω (D'.datum.indexEquiv a)`. The proof
  applies `datum_eq` to a root, so that both sides become coroots of `P`, and uses that the
  coroots of `P` are injective.
* `IsTransport.mem_base_iff`: `a ∈ b'.support ↔ P.weylGroupToPerm ω a ∈ b.support`. It
  follows from `indexEquiv_eq`, since `φ` matches the simple roots of the two pinnings and each
  `datum` matches the simple roots of its pinning with the simple coroots of its base.
* `IsTransport.torusEmbedding_eq`:
  `D'.torusEmbedding t = g · D.torusEmbedding (weylOnDual P ω t) · g⁻¹`.
* `IsTransport.rootEmbedding_eq`: for `a ∈ b'.support`,
  `D'.rootEmbedding a c = g · D.rootEmbedding (P.weylGroupToPerm ω a) c · g⁻¹`. The proof
  uses `matrix_eq`, `SplitPinning.Iso.map_rationalPoint` and `indexEquiv_eq` to identify the
  matched simple root.
* `IsTransport.relatedPinnings`: if sections `s` and `s'` satisfy `s' w = g · s w · g⁻¹`, then
  `RelatedPinnings P b L D.torusEmbedding D.rootEmbedding s b' D'.torusEmbedding
  D'.rootEmbedding s'` holds with the conjugator `g` and the Weyl element `ω`.
* `IsTransport.relatedPinnings_of_commute`: if `g` commutes with every `s w`, the same section
  `s` serves both pinnings. This is the case of §2.6.1, where `g` is Γ-invariant.

## The statement `SplittingConjugacyStatement`

`PinnedDualGroup.SplittingConjugacyStatement` quantifies over the field data, the root pairing
`P` with two bases `b` and `b'`, a topological group `W` with a continuous homomorphism
`q : W →ₜ* (K ≃ₐ[F] K)`, a matrix L-group `L`, pinned dual groups `D` and `D'` over `b` and `b'`,
and a map `s : W → GL_n(ℂ)`. It assumes:

* `s` is a pinned Weil section for both `D` and `D'` (`IsPinnedWeilSection`), so that each
  `Int s(w)` preserves both pinnings;
* there are `g₀ : L.dual` and `ω₀ : P.weylGroup` with
  `D'.torusEmbedding t = g₀ · D.torusEmbedding (weylOnDual P ω₀ t) · g₀⁻¹` for all `t`.

It asserts that there are `g : L.dual`, `ω : P.weylGroup` and `φ : D'.pinning.Iso D.pinning`
such that `g` commutes with every `s w` and `IsTransport D D' g ω φ` holds.

The second hypothesis excludes identifications of the two dual tori that differ by an
automorphism of the root datum outside the Weyl group. The conclusion is the conjugacy of
Γ-splittings under `Ĝ^Γ` cited in LS §2.6.1, together with the Weyl element of §2.6.2. With
`IsTransport.relatedPinnings_of_commute`, the statement gives `RelatedPinnings` for any two pinned
dual groups that share a pinned Weil section and have conjugate torus embeddings.

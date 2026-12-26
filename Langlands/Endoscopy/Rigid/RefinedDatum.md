# Refined endoscopic data

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632 (SHA-256 `fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), §5.3,
printed pp. 598–599, with the endoscopic groups and admissible embeddings of R. P. Langlands and
D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §§1.2–1.3, in the
form of the module `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`. The groups `Z(Ĝ̄)⁺` and
the map `Z(Ĝ̄)⁺ → Z(Ĝ)` are those of `Langlands.Endoscopy.Rigid.RefinedCenter`.

## The model

The quasi-split group `G` with its finite central subgroup `Z` is a `ReductiveObject` `XG`
(`[Z → G]`, with `XG.q : G → Ḡ` standing for `G → G/Z`), with an `F`-splitting `dG`, its dual
torus `jG` and simple root homomorphisms `xG`, such that the matrix L-group `L` is the L-group of `G`
(`IsDualGroupData L.group dG q jG xG`, where `q : W_F → Γ` is the projection). An (ordinary)
endoscopic datum `(H, 𝓗, s, η)` is a `StandardEndoscopicDatum L`: the subgroup `𝓗` of `ᴸG` and
the element `s`, with `η` the inclusion. The endoscopic group `H` is the group `XH.G` of a second
`ReductiveObject` `XH`, whose central subgroup `XH.Z` is identified with `XG.Z` by an isomorphism
`ζ`, and `XH.Gbar` stands for `H̄ = H/Z`. Its dual group is `D.dual`, realized by the dual torus
`jH` of a splitting `dH` (`IsEndoscopicGroup`), and the dual tori of `G` and `H` match through a
map `ℓ` of cocharacter lattices (`IsCompatibleDualTori`).

`ReductiveObject.IsValid` tests the kernel and surjectivity of the structural map on
`K`-points. For `XH`, interpreting `H̄` as `H/Z` via `XH.q` requires
`GroupScheme.RelativeRoot.IsFppfQuotient (GroupScheme.SubgroupFunctor.range XH.z) XH.q`.
This identifies the kernel with the specified subgroup on every test scheme. In
characteristic zero with `K` a separable closure, `hXH : XH.IsValid K` gives this
by `hXH.isFppfQuotient` in [ReductiveQuotientProof](ReductiveQuotientProof.md).
The same conclusion applies to `XG` given its validity.

For the lift in `RefinementExistsStatement`, `GroupScheme.IsCentralIsogeny XH.q`
suffices with the other hypotheses. The proof applies `centerImageSurjective`,
which uses injectivity on algebraic fundamental groups. It needs no identification
of the kernel with `XH.z`. In characteristic `p`, even the identity of `𝔾_m` with
`Z = μ_p` satisfies the point conditions and is a central isogeny, although `1 + ε`
over the dual numbers belongs to `μ_p` and lies outside its kernel. See
[Abelianized](Abelianized.md) for this distinction.

Elements of `Z(Ĥ)` are characters of `π₁(H)` (`ReductiveCenterDual`), and elements of
`Z(Ĥ̄)⁺` are characters of `π₁(H̄)/I π₁(H)` (`ReductiveDualPlus`).

## Definitions

- `IsPinnedProjection d hH p`: `p : X_*(T̄_K) → π₁(H)` is the canonical projection from the
  cocharacters of the torus `T̄` of the splitting `d` to the algebraic fundamental group. Some
  `g ∈ H(K)` conjugates `T̄_K` onto the torus of the chosen presentation of `π₁(H)` through an
  isomorphism `e`, and `p ν` is the class of `ν` transported by `e`. Two such isomorphisms `e`
  differ by an element of the Weyl group, which acts trivially on `π₁(H)`, so `p` does not depend
  on the choice; the file does not prove this.
- `pinnedCenter p χ`: the element `χ ∘ p` of the dual torus `T̂ = Hom(X_*(T̄_K), ℂˣ)` given by a
  character `χ` of `π₁(H)`. These are the characters of `X_*(T̄_K)` trivial on the coroots, i.e.
  the elements of `Z(Ĥ) ⊆ T̂`.
- `IsCanonicalCenterEmbedding dG dH ℓ zG zH`: `zH : Z → H` is the canonical embedding of the
  central subgroup `zG : Z → G` into the endoscopic group (Kaletha p. 598: "there is a canonical
  embedding `Z(G) → H`"). It is characterized through admissible embeddings: whenever both
  embeddings factor through maximal tori `T_H` of `H` and `T` of `G`, every admissible embedding
  `f : T_H → T` (`IsAdmissibleEmbedding`) carries the copy of `Z` in `T_H` to the copy in `T`.
- `IsDualToConjugation dH jH dH' jH' dual' g β`: the `F`-isomorphism `β : H → H'` is the one
  determined by `Ad(g)` on dual groups. After composing with an inner automorphism `Int(h)`,
  `h ∈ H'(K)`, `β` carries `T̄_{H,K}` to `T̄_{H',K}` through an isomorphism `e`; after conjugating
  by some `x ∈ dual'`, the conjugation by `g` carries `jH(t ∘ e_*)` to `jH'(t)` for every `t` in
  the dual torus of `H'`.
- `IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s`: `(H, 𝓗, ṡ, η)` with
  `ṡ = s ∈ Z(Ĥ̄)⁺` is a refined endoscopic datum refining `D` (Kaletha p. 598). Its fields are the
  conditions of the model above (`dualGroup`, `endoscopic`, `dualTori`), the canonical embedding
  of `Z` into `H` (`center`), and `image`: the image `centerImage s ∈ Z(Ĥ)` of `ṡ`, placed in the
  dual torus by `pinnedCenter`, is `D.s` under `jH`. Forgetting `ṡ` leaves the endoscopic datum
  `D`.
- `IsEndoscopicIsomorphism D D' hXH' dH' jH' g`: `g ∈ Ĝ` is an isomorphism of the ordinary
  endoscopic data (Kaletha p. 598): `g 𝓗 g⁻¹ = 𝓗'`, and `g s g⁻¹ = z · jH'(χ ∘ p') · s'` for some
  `z ∈ Z(Ĝ)` and some `χ ∈ Z(Ĥ')^{Γ,∘}` (`IsInFixedIdentityComponent`), with `p'` the projection
  of `IsPinnedProjection`. This is coarser than `EndoscopicDatum.IsEquivalence` of
  `Langlands.Endoscopy.Data.Basic`, which asks that `g s g⁻¹ ∈ Z(Ĝ) s'`.
- `IsRefinedIsomorphism D D' XG hXH dH jH hXH' dH' jH' ζ ζ' s s' g`: `g ∈ Ĝ` is an isomorphism of
  refined endoscopic data from `(H, 𝓗, ṡ, η)` to `(H', 𝓗', ṡ', η')` (Kaletha p. 599):
  `g 𝓗 g⁻¹ = 𝓗'`, and there are an isomorphism `β : H → H'` determined by `Ad(g)`
  (`IsDualToConjugation`) respecting the embeddings `ζ`, `ζ'` of `Z`, and its lift
  `β̄ : H̄ → H̄'` (`XH.q ≫ β̄ = β ≫ XH'.q`), such that `β̄(ṡ)` and `ṡ'` are equal in
  `π₀(Z(Ĥ̄')⁺)`. The last condition is read on character modules: `β̄(ṡ)` is the character
  `ṡ ∘ β̄⁻¹_*` of `π₁(H̄')/I π₁(H')`, and two elements of `Z(Ĥ̄')⁺` have the same image in
  `π₀(Z(Ĥ̄')⁺)` exactly when they agree on the torsion of `π₁(H̄')/I π₁(H')` (as in
  `SameComponent`).

The isomorphism `β` is determined by `g` up to inner automorphisms, which act trivially on
`π₁(H)` and `π₁(H̄)`, so the conditions on `β̄_*` do not depend on the choice.

The results on these notions (the cocycle of a refined datum is trivial, every datum with trivial
cocycle refines when `XH.q` is a central isogeny, and refined isomorphisms are ordinary
isomorphisms) are stated in
`Langlands.Endoscopy.Rigid.RefinedDatumStatement`.

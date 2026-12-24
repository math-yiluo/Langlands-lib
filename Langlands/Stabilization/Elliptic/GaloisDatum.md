# Endoscopic data as extensions of the Galois group

The module `Langlands.Stabilization.Elliptic.GaloisDatum` formulates endoscopic data
in the sense of Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math.
J. 51 (1984), §7.1, on the dual side of the matrix model `MatrixLGroup W` of the
L-group. Unlike `Langlands.Endoscopy.Data.EndoscopicDatum`, it does not require the
subgroup of `ᴸG` to have a homomorphic section over `W`.

## Source

Kottwitz (1984), §7.1, defines an endoscopic datum for `G` as a pair `(s, ρ)`: a
semisimple element `s` of `Ĝ` and a homomorphism `ρ : Γ → Out(Ĥ)`, where `Ĥ` is the
identity component of the centralizer of `s` in `Ĝ`, subject to:

- (7.1.1) for each `σ ∈ Γ`, the outer automorphism `ρ(σ)` is induced by an element of
  the normalizer of `Ĥ` in `ᴸG` whose image in `Γ` is `σ`;
- (7.1.2) the image of `s` in `Z(Ĥ)/Z(Ĝ)` is fixed by `Γ`, and its image in
  `π₀([Z(Ĥ)/Z(Ĝ)]^Γ)` lies in `𝔎(s, ρ)`, the subgroup of elements whose image in
  `H¹(F, Z(Ĝ))` is trivial (local `F`) or locally trivial (global `F`).

The lifts in (7.1.1) are chosen one `σ` at a time, and nothing makes them multiplicative
in `σ`. Equivalently, the elements of `ᴸG` that normalize `Ĥ` and induce `ρ` of their
image in `Γ` form a subgroup `𝓗` of `ᴸG` projecting onto `Γ` with `𝓗 ∩ Ĝ = Ĥ`, which
need not have a homomorphic section. Isomorphisms (7.2) are elements `g ∈ Ĝ` with
`Int(g)(Ĥ₁) = Ĥ₂` and `ρ₂ = α_g ∘ ρ₁`; for elliptic data the condition on `s` becomes
(7.3.1), `Int(g)(s₁) = s₂` modulo `Z(Ĝ)`. The group `A(s, ρ)` is `Aut(s, ρ)/Ĥ`, and
(s, ρ) is elliptic (7.3) if `(Z(Ĥ)^Γ)⁰ ⊆ Z(Ĝ)`.

## The structure `ExtensionDatum`

`ExtensionDatum L` records the subgroup `𝓗` and the element `s`. Its fields are:

- `group`, the subgroup `𝓗 ⊆ GL_n(ℂ) × W`, with `le : group ≤ L.group` and
  `isClosed`, closedness in `ᴸG`;
- `onto`: every `w ∈ W` has a lift `(g, w) ∈ 𝓗`; this is the existence half of
  (7.1.1);
- `s` with `s_mem : s ∈ L.dual` and `semisimple`;
- `dual_eq`: `𝓗 ∩ Ĝ` is the identity component of the centralizer of `s` in `Ĝ`;
- `outer_open`: there is an open subgroup `U` of `W` such that every lift `x ∈ 𝓗` of
  an element of `U` acts on `Ĥ` by conjugation as some element `h ∈ Ĥ` does; that is,
  `ρ` is trivial on `U`, as it is for a continuous homomorphism to the discrete group
  `Out(Ĥ)`;
- `cocycle` with `isCocycle : IsCocycle L cocycle` and
  `conj : (s, 1) x (s, 1)⁻¹ = (cocycle x.2, 1) x` for `x ∈ 𝓗`, the form that the
  first half of (7.1.2) takes in the matrix model: conjugation by `s` multiplies each
  element of `𝓗` by a central element. For `x = (g, w)` this gives
  `g s g⁻¹ = (cocycle w)⁻¹ s`, so with the boundary `w ↦ s⁻¹ (g s g⁻¹)` the class in
  `H¹(W, Z(Ĝ))` defined by `s` is the inverse of the class of `cocycle`. Local
  triviality does not depend on this sign. The local triviality in (7.1.2) is imposed
  separately where the datum is used.

## Definitions and results

- `dual D` is `Ĥ = 𝓗 ∩ Ĝ`, with `mem_dual_iff`, and `centre D` is `Z(Ĥ)`.
- `IsEquivalence D₁ D₂ x` says that `x ∈ Ĝ`, `x 𝓗₁ x⁻¹ = 𝓗₂` and
  `x s₁ x⁻¹ ∈ Z(Ĝ) s₂`, which are the conditions (7.2.1), (7.2.2) and (7.3.1); `Equivalent`
  is its existence. These have the same form as for `EndoscopicDatum`.
- `aut D` is the group of self-equivalences, `outKernel D` the self-equivalences acting
  on `Ĥ` by inner automorphisms of `Ĥ`, normal in `aut D` (`outKernel_normal`), and
  `Out D` the quotient. This matches `EndoscopicDatum.Out`; in Kottwitz's setting the
  centralizer of `Ĥ` in `Ĝ` lies in `Ĥ`, so `Out D` is his group `A(s, ρ)`.
- `IsElliptic D` says that the identity component of the elements of `Ĥ` centralizing
  `𝓗` lies in `Z(Ĝ)`, Kottwitz's condition in §7.3.
- `conj_mem_dual_of_mem` and `inv_mul_mem_dual`: conjugation by the matrix coordinate of
  any element of `𝓗` preserves `Ĥ`, and two lifts of the same `w` differ by an element
  of `Ĥ`.
- `projection D : 𝓗 →ₜ* W` is the continuous projection, surjective by
  `projection_surjective`.
- `toAut D : 𝓗 →* MulAut Ĥ` is the conjugation action, and `innerAut G` is the normal
  subgroup of inner automorphisms of a group `G`. The homomorphism
  `outer D : W →* MulAut Ĥ ⧸ innerAut Ĥ` is `ρ`. It is obtained from `toAut` by passing
  to the quotient by `ker (projection D)`, whose elements act by inner automorphisms
  (`toAut_mem_innerAut`), and identifying `𝓗 / ker` with `W` by surjectivity.
  `outer_apply` states that `outer D w` is the class of conjugation by any lift of `w`,
  so the class is independent of the lift. `exists_open_le_ker_outer` states that
  `outer D` is trivial on an open subgroup.

### The auxiliary split datum

Pulling `𝓗` back along its own projection gives an endoscopic datum
`auxiliary D : EndoscopicDatum (L.weilPullback (projection D)).untwisted (cocycle ∘ projection)`
over the group `𝓗`. Its subgroup `fiber D` consists of the pairs `(g, x)` with
`x ∈ 𝓗` and `(g, x.2) ∈ 𝓗`, and it has the continuous section `x ↦ (x.1, x)`. The base
of this datum is `𝓗`, not a Weil group or the Galois group. The module proves that the
pullback loses nothing:

- `auxiliary_map`: the image of `fiber D` in `GL_n(ℂ) × W` is `𝓗`;
- `auxiliary_dual` and `auxiliary_s`: the dual group and `s` are unchanged;
- `normalize_iff`: an element `x ∈ GL_n(ℂ)` normalizes `𝓗` if and only if it
  normalizes `fiber D`; the converse direction uses surjectivity of the projection;
- `mem_aut_iff`, `aut_eq`, `outKernel_eq`: the automorphism group and the inner part
  coincide as subgroups of `GL_n(ℂ)`;
- `outEquiv : Out D ≃* Out (auxiliary D)`, the identity on representatives
  (`outEquiv_mk`);
- `isElliptic_iff`: ellipticity is the same.

As a consequence, `out_finite` derives finiteness of `Out D` and the bound
`Nat.card (Out D) ≤ n ^ n` from `UntwistedOutFiniteStatement`, under the same
hypotheses on `L` (Zariski closed dual group without nontrivial normal unipotent
subgroups).

### Split data

- `split_outer_open`: if `W` has small open subgroups (`HasSmallOpenSubgroups`, from
  `Langlands.Stabilization.Elliptic.OpenKernel`), the matrix part of a continuous section
  of an `EndoscopicDatum` is trivial on an open subgroup `U`, so lifts over `U` act by
  elements of `Ĥ`.
- `ofSplit hW E` turns an endoscopic datum `E` for `L.untwisted` into an extension datum
  with the same subgroup, `s` and cocycle. The lemmas `ofSplit_group`, `ofSplit_dual`,
  `ofSplit_s`, `ofSplit_cocycle`, `ofSplit_aut`, `ofSplit_outKernel`,
  `ofSplit_isElliptic_iff`, `ofSplit_isEquivalence_iff` and `ofSplit_equivalent_iff`
  hold by definition, and `splitOut : Out (ofSplit hW E) ≃* E.Out` is the identity on
  representatives (`splitOut_mk`).
- Conversely, `toEndoscopicDatum D hs` makes an extension datum with a given continuous
  section into an endoscopic datum for its own cocycle, and
  `ofSplit_toEndoscopicDatum` states that the two constructions are inverse in this
  direction.

## Proofs

The proofs for `aut`, `outKernel` and `outKernel_normal` are those for
`EndoscopicDatum`. The auxiliary datum and its comparison lemmas follow the
pullback construction of `Langlands.Endoscopy.Data.Localization`: the matrix coordinate
is kept and the second coordinate is replaced by its projection. In `normalize_iff`,
membership of `(y, e)` in a conjugate of `fiber D` is membership of `(y, e.2)` in the
corresponding conjugate of `𝓗`, and every `(y, w)` arises from some `e` over `w`. In
`isElliptic_iff`, commuting with `(g, x)` for `(g, x) ∈ fiber D` and commuting with
`(g, x.2) ∈ 𝓗` both reduce to `h g = g h`. In `split_outer_open`, the matrix
coordinate of the section is a continuous homomorphism `W → GL_n(ℂ)`, trivial on an
open subgroup `U` by `exists_openSubgroup_le_ker`. For `x ∈ 𝓗` over `w ∈ U`, the
product `x · c(w)⁻¹ = (x.1, 1)` lies in `𝓗`, so `x.1 ∈ Ĥ` itself serves as `h`.

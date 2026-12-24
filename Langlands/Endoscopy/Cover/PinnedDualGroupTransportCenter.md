# The transport conjugator commutes with a common Weil section up to the centre

The module `Langlands.Endoscopy.Cover.PinnedDualGroupTransportCenter` contains one general fact
about pinnings and its consequence for pinned dual groups.

- The general fact: two pinned isomorphisms that differ by an inner automorphism are equal.
- The consequence: let `D'` be a transport of `D` (`PinnedDualGroup.IsTransport D D' g ω φ`,
  module `Langlands.Endoscopy.Cover.PinnedDualGroupChange`), and let `s` be a pinned Weil
  section of both `D` and `D'`. Then for every `w`, the commutator `z_w = g⁻¹ s_w g s_w⁻¹` is a
  matrix of `L.dual` and commutes with every matrix of `L.dual`.

In Langlands–Shelstad, *On the definition of transfer factors* (1987), §2.6.1, the conjugator
`g` between two Γ-splittings may be taken fixed by Γ. The consequence above is the first step
of that argument: `s_w` fixes `g` modulo the centre of `L.dual`. Making `g` itself fixed uses
Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), Lemma 1.6
(`Ĝ^Γ → (Ĝ_ad)^Γ` is surjective). That step is not in this module.

## Declarations

### General pinnings (namespace `Langlands.GroupScheme.SplitPinning.Iso`)

- `eq_of_conj_torus`: the field `k` is infinite, and `p`, `p₀` are pinnings of affine group
  schemes `H`, `G` over `k`. Let `A B : p.Iso p₀` be pinned isomorphisms, and let `x` be a
  rational point of `G`. Suppose that for every rational point `u` of the torus of `p`,
  `A(u) = x B(u) x⁻¹`. Then `A = B`.

  Proof. Put `ρ = B_T⁻¹ ≫ A_T`, an automorphism of the torus of `p₀`; here `A_T` and `B_T` are
  the torus isomorphisms of `A` and `B`. Evaluating the hypothesis at `B_T⁻¹(v)` and using the
  squares of `A` and `B` (`SplitPinning.Iso.map_inclusion`) shows that `x v x⁻¹ = ρ(v)` for
  every rational point `v` of the torus of `p₀`. Since the torus is split and `k` is infinite,
  rational points determine morphisms out of it (`IsSplitTorus.hom_ext_kpoints`). So `x` is a
  normalizing point of the torus with automorphism `ρ` (`IsNormalizingPoint`). By
  `StarActionIndependence.exists_weyl_of_isNormalizingPoint`, there is an element `w` of the
  Weyl group of `p₀` with `w(χ) = ρ⁻¹ ≫ χ` for all characters `χ`.

  The root equations of `A` and `B` (`root_eq`) give `w(B(a)) = A(a)` on root indices. Both `A`
  and `B` match the simple roots (`simple_iff`), so `w` preserves the base. A Weyl element that
  preserves the base is trivial (`SplitPinning.eq_one_of_weyl_of_based`). Hence `ρ⁻¹ ≫ χ = χ`
  for every character. Since characters determine morphisms into a split torus
  (`IsSplitTorus.hom_ext_characters`), `A_T = B_T`. The root indices also agree, since
  `A(a) = w(B(a)) = B(a)`. A pinned isomorphism is determined by these two data
  (`SplitPinning.Iso.ext_torus_index`), so `A = B`.

### Pinned dual groups (namespace `Langlands.Endoscopy.Cover`)

- `PinnedDualGroup.pinnedIso_eq_of_matrix_conj D z h`: let `A` and `B` be pinned isomorphisms
  from the pinning of a pinned dual group `D₁` to that of `D`, and let `z` be a matrix of
  `L.dual`. If `D.matrix (A y) = z * D.matrix (B y) * z⁻¹` for every complex point `y`, then
  `A = B`. The matrix `z` is `D.matrix x` for some complex point `x` (`D.dual_eq`). Since
  `D.matrix` is injective, `A(y) = x B(y) x⁻¹`, and `eq_of_conj_torus` applies.
- `IsPinnedWeilSection.commutator_mem`: for a pinned Weil section `s` of `D` and a matrix `g`
  of `L.dual`, the commutator `g⁻¹ s_w g s_w⁻¹` lies in `L.dual`. If `g = D.matrix x`, then
  `s_w g s_w⁻¹` is the matrix of `θ_w(x)`. Here `θ_w` is the pinned automorphism of
  `IsPinnedWeilSection.pinned` that realizes `Int(s_w)`.
- `PinnedDualGroup.IsTransport.commute_commutator h hs hs' w y`: for a transport
  `h : IsTransport D D' g ω φ`, and for `s` a pinned Weil section of both `D` (`hs`) and `D'`
  (`hs'`), the commutator `z_w = g⁻¹ s_w g s_w⁻¹` commutes with every `y ∈ L.dual`.

  Proof. Let `θ_w` and `θ'_w` be the pinned automorphisms of the pinnings of `D` and `D'` that
  realize `Int(s_w)` (`IsPinnedWeilSection.pinned`). The transport gives
  `D'.matrix x' = g D.matrix(φ x') g⁻¹` (`IsTransport.matrix_eq`). Apply it to `θ'_w(x')` and
  to `x'`, and compare with `D'.matrix(θ'_w x') = s_w D'.matrix(x') s_w⁻¹` and
  `D.matrix(θ_w y) = s_w D.matrix(y) s_w⁻¹`. The result is
  `D.matrix(φ(θ'_w x')) = z_w D.matrix(θ_w(φ x')) z_w⁻¹` for every complex point `x'` of `D'`.
  So the pinned isomorphisms `θ'_w.trans φ` and `φ.trans θ_w` differ by conjugation with
  `z_w ∈ L.dual`, and they are equal by `pinnedIso_eq_of_matrix_conj`.

  Every `y ∈ L.dual` is the matrix of `(φ.trans θ_w)(x')` for some `x'`, since `D.matrix` maps
  onto `L.dual` and `φ.trans θ_w` is an isomorphism. For this `x'`, the displayed identity
  becomes `y = z_w y z_w⁻¹`.

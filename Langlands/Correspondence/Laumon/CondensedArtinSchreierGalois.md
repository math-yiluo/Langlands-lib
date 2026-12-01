# The Galois action on a stalk of a pulled-back Artin–Schreier sheaf

Let `k` be a finite field with `q = Fintype.card k` elements, `Λ` a commutative ring object in
condensed abelian groups, `ψ : k → Γ(Λ)` an additive character and `L_ψ` the condensed
Artin–Schreier sheaf on the affine line `𝔸 = 𝔸¹_k` (`condensedArtinSchreierSheaf`, see the
module `Langlands.Correspondence.Laumon.CondensedArtinSchreierStalk`). This module computes how
an automorphism `σ` of a point `x : P ⟶ X'` acts on the stalk at `x` of a pullback
`M = h'^* L_ψ` along `h' : X' ⟶ 𝔸`, when `σ` moves a root of `u^q − u = x ≫ h'` by a
constant `c ∈ k`: if `q` is invertible in `Γ(Λ)` and the trivialization `σ^* ≅ 𝟭` used to define
the action is normalized on the regular module (see below), the action is multiplication by
`ψ(−c)`. The sheaf `L_ψ` is defined in
Laumon (1987), (1.1.3), pp. 138–139, from the Lang torsor `u ↦ u^q − u` of `𝔾_a`, whose fibre
over a geometric point `y` is the set of roots of `u^q − u = y`, with `k` acting by translation;
the statement here is the resulting description of the Galois action on a stalk, in the
condensed setting. All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Transport lemmas

For pullbacks of module objects over `Λ` along morphisms of schemes
(`CondensedRing.upperStar`), with their composition isomorphisms `(f ≫ g)^* ≅ g^* ⋙ f^*`
(`CondensedRing.upperStarComp`) and the transports `f₁^* ≅ f₂^*` along equalities
`f₁ = f₂` (`CondensedRing.upperStarEqToIso`, `CondensedRing.upperStarCongr`):

- `upperStarEqToIso_hom_app_comp_upperStarComp_inv_app`: transport along `x₁ = x₂` commutes
  with the composition isomorphisms `(xᵢ ≫ h')^* ≅ h'^* ⋙ xᵢ^*`.
- `upperStarCongr_hom_app_comp_upperStarEqToIso_hom_app`: transports along `a = b` and
  `b = c` compose to the transport along `a = c`.
- `upperStarComp_inv_app_comp_upperStarComp_inv_app`: the associativity of the composition
  isomorphisms, written for their inverses; it is a rearrangement of
  `CondensedRing.upperStarComp_assoc`.
- `upperStarEqToIso_hom_app_comp_condensedArtinSchreierStalkChart`: the stalk chart
  `condensedArtinSchreierStalkChart` at `y₂` precomposed with the transport along `y₁ = y₂` is
  the stalk chart at `y₁` with the same root.

The first three are proved by `subst` and `simp`, or by evaluating
`CondensedRing.upperStarComp_assoc` at a module object.

## The pulled-back stalk chart

`condensedArtinSchreierPullbackChart Λ k ψ x h' w hw : x^* h'^* L_ψ ⟶ Λ_P` is, for a root
`w : P ⟶ 𝔸` of `u^q − u = x ≫ h'` (`hw : w ≫ q = x ≫ h'`), the composition isomorphism
`x^* h'^* L_ψ ≅ (x ≫ h')^* L_ψ` followed by the stalk chart of `L_ψ` at `x ≫ h'` with root `w`.
`isIso_condensedArtinSchreierPullbackChart`: it is an isomorphism when `q` is invertible in
`Γ(Λ)`, by `isIso_condensedArtinSchreierStalkChart`.

## The Galois eigenvalue

`condensedArtinSchreierGalois_comp_chart`. Hypotheses:

- `σ : P ⟶ P` with `σ ≫ x = x` (`h`);
- `τ : σ^* ≅ 𝟭` an isomorphism of functors on module objects over `Λ_P` such that
  `τ⁻¹` at the regular module `Λ_P`, followed by the comparison `σ^* Λ_P ≅ Λ_P`
  (`condensedRegularPullbackIso`), is the identity (`hτ`);
- a root `w` of `u^q − u = x ≫ h'` with `σ ≫ w = w ≫ τ_c` (`hc`), where
  `τ_c : u ↦ u + c` is `Etale.artinSchreierTranslation k c`.

Conclusion: the Galois action
`x^* M ⟶ σ^* x^* M ≅ (σ ≫ x)^* M = x^* M` (`τ⁻¹`, the inverse composition isomorphism and the
transport along `h`), followed by the pulled-back stalk chart of `w`, equals `ψ(−c)` times the
pulled-back stalk chart. The scalars of `Γ(Λ)` act on module objects over `Λ_P` through
`Mod.linearOfRingHom` for the ring map `Γ(Λ) ⟶ Γ(Λ_P)` of `upperStarFromPoint P`.

Proof. The transport lemmas rewrite the left side as `τ⁻¹`, followed by `σ^*` of the
composition isomorphism, the composition isomorphism of `σ` and `x ≫ h'`, and the stalk chart
of `L_ψ` at `σ ≫ x ≫ h'` with root `w`. Since `w = (σ ≫ w) ≫ τ_{−c}` (from `hc` and
`Etale.artinSchreierTranslation_add`), `condensedArtinSchreierStalkChart_congr` and
`condensedArtinSchreierStalkChart_translation` turn that chart into `ψ(−c)` times the chart with
root `σ ≫ w`, which `condensedArtinSchreierStalkChart_comp_left` expresses as the pullback by
`σ` of the chart at `x ≫ h'` with root `w`. The naturality of `τ⁻¹` and `hτ` then remove `σ^*`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, (1.1.3), pp. 138–139: the
  sheaf `L_ψ` from the Lang isogeny `u ↦ u^q − u` of `𝔾_a` and the character `ψ`.
- The pullback functors `CondensedRing.upperStar` and their coherence isomorphisms are from the
  weil-conjectures library
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.*`,
  `WeilConjectures.WeilObject.Sheaf.Stalk`).

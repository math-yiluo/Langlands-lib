import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.Cohomology.ProjectiveFinite
import WeilConjectures.AlgebraicGeometry.Modules.GeneratesFibre
import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! # The restriction sequence for a Cartier twist -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

variable {X : Scheme.{u}}

/-- The ideal sequence of a closed subscheme, tensored on the right with `L`.
For invertible `L`, its quotient is the pushforward of the restriction of `L`. -/
noncomputable def cartierTwistSequence (J : X.IdealSheafData) (L : X.Modules) :
    ShortComplex X.Modules :=
  ShortComplex.mk (J.toModulesι ▷ L) (cokernel.π _) (cokernel.condition _)

theorem cartierTwistSequence_shortExact (J : X.IdealSheafData) (L : X.Modules)
    [L.IsInvertible] : (cartierTwistSequence J L).ShortExact := by
  let F := (BraidedCategory.tensorRightEquivalence L Lᵛ
    (nonempty_tensorObj_dual_iso_unit L).some).functor
  have : Mono (cartierTwistSequence J L).f := F.map_mono J.toModulesι
  have : Epi (cartierTwistSequence J L).g :=
    inferInstanceAs (Epi (cokernel.π (J.toModulesι ▷ L)))
  exact .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

/-- The cohomology of the Cartier twist quotient is the cohomology of the
restricted module on the closed subscheme, as an additive group. -/
theorem nonempty_H_cartierTwistQuotient_addEquiv (J : X.IdealSheafData) (L : X.Modules)
    [L.IsInvertible] (n : ℕ) :
    Nonempty ((cartierTwistSequence J L).X₃.H n ≃+
      ((pullback J.subschemeι).obj L).H n) := by
  obtain ⟨e⟩ := J.nonempty_cokernel_whiskerRight_iso L
  have : ((pullback J.subschemeι).obj L).IsInvertible := inferInstance
  have := IsInvertible.isQuasicoherent ((pullback J.subschemeι).obj L)
  obtain ⟨u, -⟩ := exists_H_addEquiv_pushforward_of_isAffineHom
    J.subschemeι ((pullback J.subschemeι).obj L) n
  exact ⟨(H.mapLinearEquiv e n).toAddEquiv.trans u.symm⟩

/-- If first cohomology of `L` vanishes on the closed subscheme, first
cohomology of the ideal twist surjects onto that of `L`. -/
theorem surjective_H_one_cartierTwist (J : X.IdealSheafData) (L : X.Modules)
    [L.IsInvertible] [Subsingleton (((pullback J.subschemeι).obj L).H 1)] :
    Function.Surjective (H.map (cartierTwistSequence J L).f 1) := by
  let S := cartierTwistSequence J L
  obtain ⟨e⟩ := nonempty_H_cartierTwistQuotient_addEquiv J L 1
  have : Subsingleton (S.X₃.H 1) := e.injective.subsingleton
  intro z
  exact (H.ker_map_g_eq_range_map_f (cartierTwistSequence_shortExact J L) 1).le
    (Subsingleton.elim (H.map S.g 1 z) 0)

/-- Vanishing of first cohomology for both the ideal twist and the restriction
implies its vanishing for the original invertible module. -/
theorem subsingleton_H_one_of_cartierTwist (J : X.IdealSheafData) (L : X.Modules)
    [L.IsInvertible] [Subsingleton ((J.toModules ⊗ L).H 1)]
    [Subsingleton (((pullback J.subschemeι).obj L).H 1)] : Subsingleton (L.H 1) := by
  have h := surjective_H_one_cartierTwist J L
  have : Subsingleton ((cartierTwistSequence J L).X₁.H 1) :=
    inferInstanceAs (Subsingleton ((J.toModules ⊗ L).H 1))
  have : Subsingleton ((𝟙_ X.Modules ⊗ L).H 1) := h.subsingleton
  exact subsingleton_H_of_iso (λ_ L) 1

/-- Vanishing of first cohomology of the ideal twist makes the restriction
sequence surjective on global sections. -/
theorem surjective_sections_cartierTwistQuotient_of_injective
    (J : X.IdealSheafData) (L : X.Modules) [L.IsInvertible]
    (hinj : Function.Injective (H.map (cartierTwistSequence J L).f 1)) :
    Function.Surjective ((cartierTwistSequence J L).g.app ⊤) := by
  let S := cartierTwistSequence J L
  have hS := cartierTwistSequence_shortExact J L
  intro t
  let t₀ := (H.zeroLinearEquiv S.X₃).symm t
  have ht : H.δ hS 0 t₀ ∈ (H.map S.f 1).ker := by
    rw [H.ker_map_f_eq_range_δ hS 0]
    exact ⟨t₀, rfl⟩
  have hδ : t₀ ∈ (H.δ hS 0).ker :=
    hinj (show H.map S.f 1 (H.δ hS 0 t₀) = H.map S.f 1 0 by simpa using ht)
  obtain ⟨s, hs⟩ := (H.ker_δ_eq_range_map_g hS 0).le hδ
  refine ⟨H.zeroLinearEquiv S.X₂ s, ?_⟩
  rw [← H.zeroLinearEquiv_map, hs, LinearEquiv.apply_symm_apply]

/-- Every section of the restriction lifts when the first cohomology of the
ideal twist vanishes. -/
theorem surjective_sections_cartierTwistQuotient (J : X.IdealSheafData) (L : X.Modules)
    [L.IsInvertible] [Subsingleton ((J.toModules ⊗ L).H 1)] :
    Function.Surjective ((cartierTwistSequence J L).g.app ⊤) := by
  have : Subsingleton ((cartierTwistSequence J L).X₁.H 1) :=
    inferInstanceAs (Subsingleton ((J.toModules ⊗ L).H 1))
  exact surjective_sections_cartierTwistQuotient_of_injective J L fun _ _ _ ↦ Subsingleton.elim _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lift of a section of the restricted module generates the original line
wherever the given section generates the restriction. The comparison with the
restriction may be any isomorphism of the cokernel with the pushforward. -/
theorem exists_section_lifting_generatesAt_on_cartier
    (J : X.IdealSheafData) (L : X.Modules) [L.IsInvertible]
    (hlift : Function.Surjective ((cartierTwistSequence J L).g.app ⊤))
    (t : Γ((pullback J.subschemeι).obj L, ⊤)) :
    ∃ s : Γ(L, ⊤), ∀ z : J.subscheme, GeneratesAt t z → GeneratesAt s (J.subschemeι z) := by
  let j := J.subschemeι
  let N := (pullback j).obj L
  obtain ⟨e⟩ := J.nonempty_cokernel_whiskerRight_iso L
  let ρ := cokernel.π (J.toModulesι ▷ L)
  let q : L ⟶ (pushforward j).obj N := (λ_ L).inv ≫ ρ ≫ e.hom
  let t' : Γ((pushforward j).obj N, ⊤) :=
    N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ ⊤ ≤ ⊤)).op t
  obtain ⟨s₀, hs₀⟩ := hlift (e.inv.app ⊤ t')
  have hs₀' : ρ.app ⊤ s₀ = e.inv.app ⊤ t' := hs₀
  let s := (λ_ L).hom.app ⊤ s₀
  have hs : q.app ⊤ s = t' := by
    change e.hom.app ⊤ (ρ.app ⊤ ((λ_ L).inv.app ⊤ ((λ_ L).hom.app ⊤ s₀))) = t'
    have hc : (λ_ L).inv.app ⊤ ((λ_ L).hom.app ⊤ s₀) = s₀ := by
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
      rfl
    rw [hc, hs₀', ← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app]
    rfl
  refine ⟨s, fun z ⟨W, hzW, htW⟩ ↦ ?_⟩
  obtain ⟨V, hV, hWV⟩ := j.isEmbedding.isInducing.isOpen_iff.mp W.isOpen
  let V' : X.Opens := ⟨V, hV⟩
  have hpre : j ⁻¹ᵁ V' = W := Opens.ext hWV
  have hzV : j z ∈ V' := by change z ∈ j ⁻¹ᵁ V'; rwa [hpre]
  have := IsInvertible.sheafOfModules_isInvertible L
  obtain ⟨U, hz, hUV, ℓ, hℓ⟩ := exists_isFreeGenerator L hzV
  obtain ⟨a, ha⟩ := hℓ.exists_smul_eq (L.presheaf.map (homOfLE le_top).op s)
  let tU := N.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ U.1 ≤ ⊤)).op t
  have hUW : j ⁻¹ᵁ U.1 ≤ W := hpre ▸ j.preimage_mono hUV
  have htU : IsFreeGenerator tU := by
    have h := htW.map hUW
    rwa [presheaf_map_homOfLE_map_homOfLE] at h
  let b₀ : Γ(N, j ⁻¹ᵁ U.1) := q.app U.1 ℓ
  have heq : (j.app U.1 a) • b₀ = tU := by
    change (a : Γ(X, U.1)) • (q.app U.1 ℓ : Γ((pushforward j).obj N, U.1)) = _
    rw [← Hom.app_smul, ha, Hom.app_presheaf_map, hs, pushforward_obj_presheaf_map]
    exact presheaf_map_homOfLE_map_homOfLE _ _ _
  obtain ⟨b, hb⟩ := htU.exists_smul_eq b₀
  have hone : j.app U.1 a * b = 1 := htU.smul_left_injective (by
    change (j.app U.1 a * b) • tU = (1 : Γ(J.subscheme, j ⁻¹ᵁ U.1)) • tU
    rw [one_smul, mul_smul, hb, heq])
  let α : Γ(J.subscheme, j ⁻¹ᵁ U.1)ˣ := ⟨_, b, hone, by rwa [mul_comm]⟩
  have hu : IsUnit (j.app U.1 a) := α.isUnit
  apply generatesAt_of_mem_basicOpen hℓ ha.symm
  have hz' : z ∈ j ⁻¹ᵁ X.basicOpen a := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
    exact hz
  exact hz'

/-- A lift of a global free generator generates at every point of the divisor. -/
theorem exists_section_generating_on_cartier_of_surjective
    (J : X.IdealSheafData) (L : X.Modules) [L.IsInvertible]
    (hlift : Function.Surjective ((cartierTwistSequence J L).g.app ⊤))
    (t : Γ((pullback J.subschemeι).obj L, ⊤)) (ht : IsFreeGenerator t) :
    ∃ s : Γ(L, ⊤), ∀ z : J.subscheme, GeneratesAt s (J.subschemeι z) := by
  obtain ⟨s, hs⟩ := exists_section_lifting_generatesAt_on_cartier J L hlift t
  refine ⟨s, fun z ↦ hs z ⟨⊤, Opens.mem_top z, ?_⟩⟩
  rwa [presheaf_map_id_apply]

/-- The ideal cancels one factor of its dual in a positive Cartier twist. -/
noncomputable def cartierTwistCancel (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (L : X.Modules) (n : ℕ) :
    J.toModules ⊗ (J.toModulesᵛ.tensorPow (n + 1) ⊗ L) ≅ J.toModulesᵛ.tensorPow n ⊗ L := by
  have := hJ.isInvertible_toModules
  let e := (nonempty_tensorObj_dual_iso_unit J.toModules).some
  change J.toModules ⊗ ((J.toModulesᵛ ⊗ J.toModulesᵛ.tensorPow n) ⊗ L) ≅ _
  exact (α_ _ _ _).symm ≪≫
    whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _) L

/-- First cohomology vanishes through an interval of positive Cartier twists
if it vanishes for the initial twist and on the intervening restrictions to the divisor. -/
theorem subsingleton_H_one_cartierTwistPowers (J : X.IdealSheafData) (hJ : J.IsInvertible)
    (L : X.Modules) [L.IsInvertible] [Subsingleton (L.H 1)] (n : ℕ)
    (h : ∀ i, 0 < i → i ≤ n →
      Subsingleton (((pullback J.subschemeι).obj (J.toModulesᵛ.tensorPow i ⊗ L)).H 1)) :
    Subsingleton ((J.toModulesᵛ.tensorPow n ⊗ L).H 1) := by
  have := hJ.isInvertible_dual_toModules
  induction n with
  | zero =>
    exact subsingleton_H_of_iso (λ_ L).symm 1
  | succ n ih =>
    have := ih fun i hi hin ↦ h i hi (Nat.le_succ_of_le hin)
    have := subsingleton_H_of_iso (cartierTwistCancel J hJ L n).symm 1
    have := h (n + 1) (Nat.succ_pos _) le_rfl
    exact subsingleton_H_one_of_cartierTwist J (J.toModulesᵛ.tensorPow (n + 1) ⊗ L)

end Langlands.AbelianScheme

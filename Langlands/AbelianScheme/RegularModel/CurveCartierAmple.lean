import Langlands.AbelianScheme.RegularModel.CartierTwistCohomology
import Langlands.AbelianScheme.RegularModel.VeryAmplePowers
import WeilConjectures.AlgebraicGeometry.ComponentIntersectionsFinite
import WeilConjectures.AlgebraicGeometry.Modules.AffineComplement
import WeilConjectures.AlgebraicGeometry.Modules.PicardAffine
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.OfInvertible
import WeilConjectures.AlgebraicGeometry.SectionNonvanishingZeroLocus
import WeilConjectures.AlgebraicGeometry.Modules.Ample
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Ampleness of a Cartier divisor meeting the curve components -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits hiding pullback
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- A proper morphism out of a Noetherian scheme of dimension at most one is
finite if it is nonconstant on each nonsingleton irreducible component. -/
theorem isFinite_of_nonconstant_on_curveComponents {Y Z : Scheme.{u}} [IsNoetherian Y]
    (f : Y ⟶ Z) [IsProper f] (hdim : topologicalKrullDim Y ≤ 1)
    (hf : ∀ C ∈ irreducibleComponents Y, C.Subsingleton ∨
      ∃ a ∈ C, ∃ b ∈ C, f a ≠ f b) : IsFinite f := by
  have hfinite (z : Z) (C : Set Y) (hC : C ∈ irreducibleComponents Y) :
      (f ⁻¹' {z} ∩ C).Finite := by
    rcases hf C hC with hsingle | ⟨a, ha, b, hb, hab⟩
    · exact hsingle.finite.subset Set.inter_subset_right
    have hc := isClosed_of_mem_irreducibleComponents C hC
    let : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    let : QuasiSober C := hc.isClosedEmbedding_subtypeVal.quasiSober
    have hdimC : topologicalKrullDim C ≤ 1 :=
      Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim
    by_cases hz : IsClosed ({z} : Set Z)
    · let W : Set C := Subtype.val ⁻¹' (f ⁻¹' {z})ᶜ
      have hW : IsOpen W := (hz.preimage f.continuous).isOpen_compl.preimage continuous_subtype_val
      have hne : W.Nonempty := by
        by_cases haz : f a = z
        · exact ⟨⟨b, hb⟩, fun h ↦ hab (haz.trans h.symm)⟩
        · exact ⟨⟨a, ha⟩, haz⟩
      exact ((hW.finite_compl_of_topologicalKrullDim_le_one hdimC hne).image
        (Subtype.val : C → Y)).subset fun x hx ↦ ⟨⟨x, hx.2⟩, not_not.mpr hx.1, rfl⟩
    · let η := genericPoint C
      refine (Set.finite_singleton η.1).subset fun x hx ↦ ?_
      let x' : C := ⟨x, hx.2⟩
      by_contra hne
      have hη : η ∉ closure ({x'} : Set C) := fun h ↦
        hne (congrArg Subtype.val ((specializes_iff_mem_closure.mpr h).antisymm
          (genericPoint_specializes x')).eq)
      have hx' : IsClosed ({x'} : Set C) :=
        isClosed_closure.isOpen_compl.isClosed_singleton_of_mem_compl hdimC ⟨η, hη⟩
          (not_not.mpr (subset_closure rfl))
      have hxcl : IsClosed ({x} : Set Y) := by simpa [x'] using hc.isClosedMap_subtype_val _ hx'
      exact hz (by simpa only [Set.image_singleton, show f x = z from hx.1]
        using f.isClosedMap _ hxcl)
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton _ fun z ↦ by
    have h := (finite_irreducibleComponents_of_isNoetherian (X := Y)).biUnion (hfinite z)
    refine h.subset fun x hx ↦ Set.mem_iUnion₂.mpr
      ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
        hx, mem_irreducibleComponent⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

/-- Some positive power of the dual of a Cartier ideal has surjective restriction
on global sections when the Cartier divisor is finite over the ground field. -/
private theorem exists_surjective_cartierPowerRestriction {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (J : Y.IdealSheafData) (hJ : J.IsInvertible)
    [IsAffine J.subscheme] :
    ∃ n : ℕ, Function.Surjective
      ((cartierTwistSequence J (J.toModulesᵛ.tensorPow (n + 1))).g.app ⊤) := by
  classical
  have := hJ.isInvertible_toModules
  have := hJ.isInvertible_dual_toModules
  let L := J.toModulesᵛ
  let F (n : ℕ) := (L.tensorPow n).finrankH k 1
  let S (n : ℕ) := cartierTwistSequence J (L.tensorPow (n + 1))
  have hsurj (n : ℕ) : Function.Surjective (H.map (S n).f 1) := by
    let G := (pullback J.subschemeι).obj (L.tensorPow (n + 1))
    have : G.IsInvertible := inferInstanceAs (((pullback J.subschemeι).obj
      (L.tensorPow (n + 1))).IsInvertible)
    have := IsInvertible.isQuasicoherent G
    have : Subsingleton (G.H 1) := subsingleton_H_succ_of_isAffine G 0
    exact surjective_H_one_cartierTwist J (L.tensorPow (n + 1))
  obtain ⟨e⟩ := nonempty_tensorObj_dual_iso_unit J.toModules
  let c (n : ℕ) : (S n).X₁ ≅ L.tensorPow n :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso e _ ≪≫ λ_ _
  have hfd (n : ℕ) : FiniteDimensional k ((L.tensorPow n).H 1) :=
    finiteDimensional_H k (L.tensorPow n) 1
  have hfd₁ (n : ℕ) : FiniteDimensional k ((S n).X₁.H 1) := by
    have := hfd n
    exact FiniteDimensional.of_injective (H.mapLinearMap k (c n).hom 1)
      (H.mapLinearEquiv (c n) 1).injective
  have hfd₂ (n : ℕ) : FiniteDimensional k ((S n).X₂.H 1) := by
    have := hfd (n + 1)
    exact FiniteDimensional.of_injective (H.mapLinearMap k (λ_ (L.tensorPow (n + 1))).hom 1)
      (H.mapLinearEquiv (λ_ (L.tensorPow (n + 1))) 1).injective
  have hleft (n : ℕ) : (S n).X₁.finrankH k 1 = F n := finrankH_congr k (c n) 1
  have hright (n : ℕ) : (S n).X₂.finrankH k 1 = F (n + 1) := finrankH_congr k (λ_ _) 1
  have hle (n : ℕ) : F (n + 1) ≤ F n := by
    have := hfd₁ n
    have h := LinearMap.finrank_le_finrank_of_surjective
      (f := H.mapLinearMap k (S n).f 1) (hsurj n)
    rw [← hleft n, ← hright n]
    exact h
  have hex : ∃ a : ℕ, ∃ n, F n = a := ⟨F 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hmin : Nat.find hex ≤ F (n + 1) := Nat.find_min' hex ⟨n + 1, rfl⟩
  have heq : F n = F (n + 1) := le_antisymm (hn.trans_le hmin) (hle n)
  have := hfd₁ n
  have := hfd₂ n
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((hleft n).trans (heq.trans (hright n).symm))
    (f := H.mapLinearMap k (S n).f 1)).mpr (hsurj n)
  exact ⟨n, surjective_sections_cartierTwistQuotient_of_injective J _ hinj⟩

/-- On a proper scheme of dimension at most one over a field, the dual ideal
of an effective Cartier divisor is ample if the divisor is finite and has
nonempty proper intersection with each nonsingleton irreducible component. -/
theorem isAmple_dual_toModules_of_meets_curveComponents {k : Type u} [Field k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [IsProper p] (hdim : topologicalKrullDim Y ≤ 1)
    (J : Y.IdealSheafData) (hJ : J.IsInvertible) [IsFinite (J.subschemeι ≫ p)]
    (hmeets : ∀ C ∈ irreducibleComponents Y, C.Subsingleton ∨
      ∃ a ∈ C, ∃ b ∈ C, a ∈ (J.support : Set Y) ∧ b ∉ (J.support : Set Y)) :
    @IsAmple Y J.toModulesᵛ hJ.isInvertible_dual_toModules := by
  classical
  let : Y.Over (Spec (.of k)) := ⟨p⟩
  have : IsProper (Y ↘ Spec (.of k)) := by
    change IsProper p
    infer_instance
  have : IsNoetherian Y := isNoetherian_of_isProper k
  have := hJ.isInvertible_toModules
  let := hJ.isInvertible_dual_toModules
  let L := J.toModulesᵛ
  let j := J.subschemeι
  let q := j ≫ p
  have : IsAffine J.subscheme := isAffine_of_isAffineHom q
  have : Finite J.subscheme := by
    have hz := q.finite_preimage_singleton (default : Spec (.of k))
    have he : q ⁻¹' ({default} : Set (Spec (.of k))) = Set.univ := by ext a; simp [Subsingleton.elim (q a) default]
    rw [he] at hz
    exact Set.finite_univ_iff.mp hz
  have : Finite (MaximalSpectrum Γ(J.subscheme, ⊤)) :=
    Finite.of_injective (J.subscheme.toSpecΓ.homeomorph.symm ∘ MaximalSpectrum.toPrimeSpectrum)
      (J.subscheme.toSpecΓ.homeomorph.symm.injective.comp MaximalSpectrum.toPrimeSpectrum_injective)
  obtain ⟨n, hsurj⟩ := exists_surjective_cartierPowerRestriction (k := k) J hJ
  let N := L.tensorPow (n + 1)
  let G := (pullback j).obj N
  have := IsInvertible.sheafOfModules_isInvertible N
  have := IsInvertible.sheafOfModules_isInvertible G
  obtain ⟨t, ht⟩ := exists_isFreeGenerator_of_isAffineOpen G (isAffineOpen_top _)
  obtain ⟨s₁, hs₁⟩ := exists_section_generating_on_cartier_of_surjective J N hsurj t ht
  obtain ⟨s, hs⟩ := hJ.exists_zeroLocus_eq
  let s₀ := tensorPowSectionOne s (n + 1) ⊤
  let σ : ULift.{u} (Fin 2) → Γ(N, ⊤) := fun i ↦ ![s₀, s₁] i.down
  let W := fun i ↦ generatingLocus (σ i)
  have hW₀ : W ⟨0⟩ = J.support.compl := by
    ext x
    change x ∈ generatingLocus s₀ ↔ _
    rw [mem_generatingLocus, generatesAt_iff_mem_compl_support,
      compl_support_zeroLocus_tensorPowSection L s (Nat.succ_pos n), hs]
    exact Iff.rfl
  have hcover : ⨆ i, W i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    by_cases hx : x ∈ (J.support : Set Y)
    · rw [← J.range_subschemeι] at hx
      obtain ⟨z, rfl⟩ := hx
      exact Opens.mem_iSup.mpr ⟨⟨1⟩, mem_generatingLocus.mpr (hs₁ z)⟩
    · exact Opens.mem_iSup.mpr ⟨⟨0⟩, hW₀.symm ▸ hx⟩
  obtain ⟨f, hf, ε, hε, hcoord⟩ := ProjectiveSpace.exists_hom_twistRestrict σ W
    (fun i ↦ isFreeGenerator_generatingLocus (σ i)) p hcover
  have : IsProper (f ≫ ℙ(ULift.{u} (Fin 2); Spec (.of k)) ↘ Spec (.of k)) := by
    rw [hf]
    infer_instance
  have : IsProper f := IsProper.of_comp f (ℙ(ULift.{u} (Fin 2); Spec (.of k)) ↘ Spec (.of k))
  have hpre i : W i = f ⁻¹ᵁ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) i :=
    ProjectiveSpace.generatingLocus_eq_preimage_standardOpen ε hcoord i
  have : IsFinite f := isFinite_of_nonconstant_on_curveComponents f hdim fun C hC ↦ by
    rcases hmeets C hC with hsingle | ⟨a, ha, b, hb, had, hbd⟩
    · exact Or.inl hsingle
    refine Or.inr ⟨a, ha, b, hb, fun hab ↦ ?_⟩
    have hbw : f b ∈ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) ⟨0⟩ := by
      have h : b ∈ W ⟨0⟩ := hW₀.symm ▸ hbd
      rw [hpre] at h
      exact h
    have haw : a ∈ W ⟨0⟩ := by
      rw [hpre]
      show f a ∈ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) ⟨0⟩
      rw [hab]
      exact hbw
    have hac : a ∈ J.support.compl := hW₀ ▸ haw
    exact hac had
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, W i from hcover.symm ▸ Opens.mem_top x)
  refine ⟨n + 1, Nat.succ_pos n, σ i, W i, hi, ?_, ?_⟩
  · rw [hpre]
    exact (ProjectiveSpace.isAffineOpen_standardOpen _ _ i).preimage f
  · intro y
    exact mem_generatingLocus_iff_nonvanishing N (σ i) y

end Langlands.AbelianScheme

import Langlands.AbelianScheme.RegularModel.IntegralCurveDegree
import WeilConjectures.AlgebraicGeometry.Curve.SerreDuality
import WeilConjectures.AlgebraicGeometry.Hilbert.Curve
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Line.ProjectiveLineInfinityPicard

/-! # Morphisms from an integral proper curve to the projective line -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules

/-- A nonconstant morphism from a proper integral curve to the projective line is finite
and flat. The source curve may be singular. -/
theorem isFinite_flat_projectiveLine_of_nonconstant {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] (p : E ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim E ≤ 1) (φ : E ⟶ ProjectiveLine (Spec (.of k)))
    (hp : φ ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = p)
    (hnc : ∃ a b : E, φ a ≠ φ b) : IsFinite φ ∧ Flat φ := by
  let P := ProjectiveLine (Spec (.of k))
  have : IsLocallyNoetherian E := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace E := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian E := ⟨⟩
  have : IsProper (φ ≫ P ↘ Spec (.of k)) := hp ▸ inferInstanceAs (IsProper p)
  have : IsProper φ := IsProper.of_comp φ (P ↘ Spec (.of k))
  have hnclosed : ¬ IsClosed ({φ (genericPoint E)} : Set P) := by
    intro hclosed
    have he (a : E) : φ a = φ (genericPoint E) :=
      Set.mem_singleton_iff.mp
        ((φ.base.hom.map_specializes (genericPoint_specializes a)).mem_closed hclosed
          (Set.mem_singleton _))
    obtain ⟨a, b, hab⟩ := hnc
    exact hab ((he a).trans (he b).symm)
  have hgeneric : φ (genericPoint E) = genericPoint P :=
    Scheme.eq_genericPoint_of_not_isClosed (topologicalKrullDim_projectiveLine_le_one k) hnclosed
  have hfinite (y : P) : (φ ⁻¹' {y}).Finite := by
    by_cases hy : IsClosed ({y} : Set P)
    · have hclosed := hy.preimage φ.continuous
      have hη : genericPoint E ∉ φ ⁻¹' {y} := by
        intro he
        exact hnclosed (Set.mem_singleton_iff.mp he ▸ hy)
      simpa using IsOpen.finite_compl_of_topologicalKrullDim_le_one hdim
        hclosed.isOpen_compl ⟨_, hη⟩
    · refine (Set.finite_singleton (genericPoint E)).subset fun a ha ↦ ?_
      have hea : φ a = y := ha
      refine Scheme.eq_genericPoint_of_not_isClosed hdim fun hclosed ↦ hy ?_
      simpa only [Set.image_singleton, hea] using φ.isClosedMap {a} hclosed
  have : LocallyQuasiFinite φ := locallyQuasiFinite_iff_finite_preimage_singleton.mpr hfinite
  refine ⟨IsFinite.of_isProper_of_locallyQuasiFinite φ, Flat.of_stalkMap φ fun a ↦ ?_⟩
  have := Scheme.valuationRing_stalk (P ↘ Spec (.of k)) (φ a)
  have hstalk : Function.Injective (φ.stalkMap a) := by
    let h := genericPoint_specializes a
    have hcomm := Scheme.Hom.stalkSpecializes_stalkMap φ (genericPoint E) a h
    have hF : IsField (P.presheaf.stalk (φ (genericPoint E))) :=
      hgeneric ▸ Field.toIsField P.functionField
    have hinj : Function.Injective
        (P.presheaf.stalkSpecializes (φ.base.hom.map_specializes h) ≫
          φ.stalkMap (genericPoint E)) := by
      let := hF.toField
      exact (RingHom.injective (φ.stalkMap (genericPoint E)).hom).comp
        (Scheme.injective_stalkSpecializes _)
    rw [hcomm] at hinj
    exact Function.Injective.of_comp hinj
  algebraize [(φ.stalkMap a).hom]
  change Module.Flat (P.presheaf.stalk (φ a)) (E.presheaf.stalk a)
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr hstalk

/-- For a finite flat morphism to the projective line over a field, it suffices to
compute rank one on the fibre at infinity to show that the morphism is an isomorphism. -/
theorem isIso_projectiveLine_of_finrankΓ_pullback_infinity_eq_one {k : Type u} [Field k]
    {E : Scheme.{u}} (φ : E ⟶ ProjectiveLine (Spec (.of k))) [IsFinite φ] [Flat φ]
    (hrank : (pullback.snd φ (ProjectiveLine.infinity (Spec (.of k)))).finrankΓ = 1) :
    IsIso φ := by
  let S := Spec (.of k)
  let P := ProjectiveLine S
  let s := ProjectiveLine.infinity S
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ S)
  have : LocallyOfFinitePresentation φ :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let a : S := IsLocalRing.closedPoint k
  have ha : φ.finrank (s a) = 1 := by
    rw [φ.finrank_eq_fiberDegree, ← Scheme.Hom.fiberDegree_of_isPullback φ
      (IsPullback.of_hasPullback φ s) a, fiberDegree_eq_finrankΓ]
    exact hrank
  refine φ.isIso_iff_finrank_eq.mpr (funext fun y ↦ ?_)
  exact (φ.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace y (s a)).trans ha

private theorem isIso_of_finite_finrankΓ_eq_one {k : Type u} [Field k]
    {D : Scheme.{u}} (p : D ⟶ Spec (.of k)) [IsFinite p] (h : p.finrankΓ = 1) : IsIso p := by
  have : IsAffine D := isAffine_of_isAffineHom p
  let a := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  let := p.ΓAlgebra
  have ha : Function.Bijective a :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h
  have : IsIso a := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ha
  have he : D.toSpecΓ ≫ Spec.map a = p := by
    change D.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) = p
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  rw [← he]
  infer_instance

private theorem degree_add_one_le_finrankH_zero_of_genus_zero {k : Type u} [Field k]
    {E : Scheme.{u}} [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] (hdim : topologicalKrullDim E ≤ 1)
    (hg : E.arithmeticGenus k = 0) (L : E.Modules) :
    L.degree k + 1 ≤ (L.finrankH k 0 : ℤ) := by
  let O : E.Modules := 𝟙_ E.Modules
  have : IsNoetherian E := isNoetherian_of_isProper k
  have hχ (N : E.Modules) : N.eulerChar k = (N.finrankH k 0 : ℤ) - N.finrankH k 1 := by
    have h := eulerChar_eq_sum_range k N (n := 1) (by simpa using hdim)
    simpa [Finset.sum_range_succ, sub_eq_add_neg] using h
  have ho : O.finrankH k 0 = 1 := finrankH_unit_zero
  change O.finrankH k 1 = 0 at hg
  change L.eulerChar k - O.eulerChar k + 1 ≤ _
  rw [hχ L, hχ O, ho, hg]
  omega

private theorem nontrivial_H_zero_of_finrankH_pos {k : Type u} [Field k]
    {E : Scheme.{u}} [E.Over (Spec (.of k))] {L : E.Modules} (h : 0 < L.finrankH k 0) :
    Nontrivial (L.H 0) := by
  by_contra! h'
  exact h.ne' (Module.finrank_zero_of_subsingleton : L.finrankH k 0 = 0)

/-- Every degree-zero line bundle on a proper integral genus-zero curve with
constant field `k` is trivial. A nonzero section has a finite Cartier zero
scheme of degree zero and hence generates everywhere. -/
theorem nonempty_iso_unit_of_genus_zero_degree_zero {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] (hdim : topologicalKrullDim E ≤ 1)
    (hg : E.arithmeticGenus k = 0) (L : E.Modules) [L.IsInvertible] (hd : L.degree k = 0) :
    Nonempty (L ≅ 𝟙_ E.Modules) := by
  let p := E ↘ Spec (.of k)
  have h₀ := degree_add_one_le_finrankH_zero_of_genus_zero hdim hg L
  have : Nontrivial (L.H 0) := nontrivial_H_zero_of_finrankH_pos (k := k) (by omega)
  obtain ⟨s, hs⟩ := exists_ne_zero_of_nontrivial_H_zero L
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ E.Modules)
  have := IsInvertible.sheafOfModules_isInvertible L
  let J := s.zeroLocus
  have hJ : J.IsInvertible := s.isInvertible_zeroLocus hs
  let u := J.subschemeι ≫ p
  have : IsFinite u :=
    isFinite_properClosedSubscheme_of_dim_le_one p hdim J
      (fun h ↦ hs ((Hom.zeroLocus_eq_bot_iff s).mp h))
  obtain ⟨e⟩ := s.nonempty_iso_dual_toModules_tensorObj hJ
  have hD := degree_dual_toModules_eq_finrankΓ p J hJ
  have hd0 : u.finrankΓ = 0 := by
    exact_mod_cast hD.symm.trans ((degree_congr k (e ≪≫ ρ_ _)).symm.trans hd)
  have hempty : IsEmpty J.subscheme := by
    rw [← not_nonempty_iff]
    intro hn
    exact (u.finrankΓ_pos_of_isFinite).ne' hd0
  have hsupp (x : E) : x ∉ (J.support : Set E) := by
    rw [← J.range_subschemeι]
    exact fun ⟨y, _⟩ ↦ isEmptyElim y
  have : IsIso s := by
    refine isIso_of_isFreeGenerator s fun x ↦ ?_
    let t := s.app ⊤ (unitSectionsEquiv ⊤ 1)
    let W := generatingLocus t
    have hx : x ∈ W := mem_generatingLocus.mpr
      ((generatesAt_iff_mem_compl_support s x).2 (hsupp x))
    refine ⟨W, unitSectionsEquiv W 1, hx, isFreeGenerator_one W, ?_⟩
    rw [← presheaf_map_app_unitSectionsEquiv_one s (le_top : W ≤ ⊤)]
    exact isFreeGenerator_generatingLocus t
  exact ⟨(asIso s).symm⟩

/-- A degree-one line bundle on a proper integral genus-zero curve with
constant field `k` has a section whose zero scheme is a `k`-rational point. -/
private theorem exists_section_zeroLocus_rationalPoint {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (.of k))]
    [IsProper (E ↘ Spec (.of k))] [Scheme.GlobalSectionsBijective k E]
    (hdim : topologicalKrullDim E ≤ 1) (hg : E.arithmeticGenus k = 0)
    (L : E.Modules) [L.IsInvertible] (hd : L.degree k = 1) :
    2 ≤ L.finrankH k 0 ∧
      ∃ (s : 𝟙_ E.Modules ⟶ L) (x : (E ↘ Spec (.of k)).fieldPoints k),
        s ≠ 0 ∧ x.1.ker = s.zeroLocus ∧ Nonempty (x.1.ker.toModules ⊗ L ≅ 𝟙_ E.Modules) := by
  let p := E ↘ Spec (.of k)
  let O : E.Modules := 𝟙_ E.Modules
  have h₀ := degree_add_one_le_finrankH_zero_of_genus_zero hdim hg L
  have hL : 2 ≤ L.finrankH k 0 := by omega
  have : Nontrivial (L.H 0) := nontrivial_H_zero_of_finrankH_pos (k := k) (by omega)
  obtain ⟨s, hs⟩ := exists_ne_zero_of_nontrivial_H_zero L
  have := IsInvertible.sheafOfModules_isInvertible O
  have := IsInvertible.sheafOfModules_isInvertible L
  let J := s.zeroLocus
  have hJ : J.IsInvertible := s.isInvertible_zeroLocus hs
  let u := J.subschemeι ≫ p
  have : IsFinite u :=
    isFinite_properClosedSubscheme_of_dim_le_one p hdim J
      (fun h ↦ hs ((Hom.zeroLocus_eq_bot_iff s).mp h))
  obtain ⟨e⟩ := s.nonempty_iso_dual_toModules_tensorObj hJ
  let eL : L ≅ J.toModulesᵛ := e ≪≫ ρ_ _
  have hdJ : J.toModulesᵛ.degree k = 1 := (degree_congr k eL).symm.trans hd
  have hu : u.finrankΓ = 1 := by
    have h := degree_dual_toModules_eq_finrankΓ p J hJ
    exact_mod_cast h.symm.trans hdJ
  have : IsIso u := isIso_of_finite_finrankΓ_eq_one u hu
  let x : p.fieldPoints k := ⟨inv u ≫ J.subschemeι, by
    rw [Category.assoc, show J.subschemeι ≫ p = u from rfl, IsIso.inv_hom_id]
    simp⟩
  have hx : x.1.ker = J :=
    (Scheme.Hom.ker_comp_of_isIso _ _).trans J.ker_subschemeι
  have := hJ.isInvertible_toModules
  obtain ⟨eJ⟩ := nonempty_tensorObj_dual_iso_unit J.toModules
  exact ⟨hL, s, x, hs, hx, ⟨eqToIso (congrArg (fun I : E.IdealSheafData ↦ I.toModules ⊗ L) hx) ≪≫
    whiskerLeftIso _ eL ≪≫ eJ⟩⟩

private theorem exists_generatesAt_of_h0_gt_ker {k : Type u} [Field k]
    {E : Scheme.{u}} [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    (L : E.Modules) [L.IsInvertible] (x : (E ↘ Spec (.of k)).fieldPoints k)
    (hJ : x.1.ker.IsInvertible)
    (h : (x.1.ker.toModules ⊗ L).finrankH k 0 < L.finrankH k 0) :
    ∃ t : Γ(L, ⊤), GeneratesAt t (x.1 default) := by
  by_contra! hnone
  have := hJ.isInvertible_toModules
  have := IsInvertible.sheafOfModules_isInvertible L
  let S := ShortComplex.mk (x.1.ker.toModulesι ▷ L) (cokernel.π _) (cokernel.condition _)
  let F := (BraidedCategory.tensorRightEquivalence L Lᵛ
    (nonempty_tensorObj_dual_iso_unit L).some).functor
  have : Mono S.f := F.map_mono x.1.ker.toModulesι
  have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have hzero (z : S.X₂.H 0) : H.map S.g 0 z = 0 := by
    let t := (λ_ L).hom.app ⊤ (H.zeroLinearEquiv S.X₂ z)
    have hz := app_cokernel_π_eq_zero_of_not_generatesAt L x t (hnone t)
    dsimp only [t] at hz
    rw [Hom.comp_app, ConcreteCategory.comp_apply, inv_app_hom_app_apply_of_iso] at hz
    apply (H.zeroLinearEquiv S.X₃).injective
    rw [map_zero, H.zeroLinearEquiv_map]
    exact hz
  have hsurj : Function.Surjective (H.mapLinearMap k S.f 0) := by
    intro z
    have hm : z ∈ (H.map S.g 0).ker := hzero z
    rw [H.ker_map_g_eq_range_map_f hS 0] at hm
    exact hm
  have : S.X₁.IsInvertible := inferInstanceAs ((x.1.ker.toModules ⊗ L).IsInvertible)
  have : SheafOfModules.IsInvertible.{u, u, u} S.X₁ := IsInvertible.sheafOfModules_isInvertible _
  have := SheafOfModules.IsInvertible.isFiniteLocallyFree S.X₁
  have := SheafOfModules.IsFiniteLocallyFree.isFinitePresentation S.X₁
  have := finiteDimensional_H_of_isProper (k := k) S.X₁ 0
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  change S.X₂.finrankH k 0 ≤ S.X₁.finrankH k 0 at hle
  rw [show S.X₂.finrankH k 0 = L.finrankH k 0 from finrankH_congr k (λ_ L) 0] at hle
  exact (not_le_of_gt h) hle

/-- The two sections in the degree-one linear system furnish a nonconstant morphism
to the projective line whose pullback of `𝒪(1)` is the given bundle. -/
private theorem exists_projectiveLine_twistRestrict {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] (hdim : topologicalKrullDim E ≤ 1)
    (hg : E.arithmeticGenus k = 0) (L : E.Modules) [L.IsInvertible] (hd : L.degree k = 1) :
    ∃ φ : E ⟶ ProjectiveLine (Spec (.of k)),
      φ ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = E ↘ Spec (.of k) ∧
      (∃ a b : E, φ a ≠ φ b) ∧ Nonempty (ProjectiveSpace.twistRestrict φ 1 ≅ L) := by
  classical
  let p := E ↘ Spec (.of k)
  have := IsInvertible.sheafOfModules_isInvertible L
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ E.Modules)
  obtain ⟨hL, s, x, hs, hx, ⟨e⟩⟩ := exists_section_zeroLocus_rationalPoint hdim hg L hd
  have hJ : x.1.ker.IsInvertible := by
    rw [hx]
    exact s.isInvertible_zeroLocus hs
  have h0 : (x.1.ker.toModules ⊗ L).finrankH k 0 = 1 :=
    (finrankH_congr k e 0).trans finrankH_unit_zero
  obtain ⟨t, ht⟩ := exists_generatesAt_of_h0_gt_ker L x hJ (by omega)
  let y := x.1 default
  have : IsClosedImmersion x.1 := by
    have he : x.1 ≫ p = 𝟙 _ := by simpa using x.2
    exact isClosedImmersion_of_comp_eq_id _ _ he
  have hsupport : (s.zeroLocus.support : Set E) = {y} := by
    rw [← hx, Scheme.Hom.support_ker]
    have hr : Set.range x.1 = {y} := by
      ext z
      exact ⟨fun ⟨a, ha⟩ ↦ Set.mem_singleton_iff.mpr
          (ha.symm.trans (congrArg x.1 (Subsingleton.elim a default))),
        fun h ↦ ⟨default, (Set.mem_singleton_iff.mp h).symm⟩⟩
    rw [hr, (p.isClosed_singleton_fieldPoints x).closure_eq]
  let σ : ULift.{u} (Fin 2) → Γ(L, ⊤) :=
    fun i ↦ ![s.app ⊤ (unitSectionsEquiv ⊤ 1), t] i.down
  let W := fun i ↦ generatingLocus (σ i)
  have hW₀ : (W ⟨0⟩ : Set E) = {y}ᶜ := by
    ext z
    change z ∈ generatingLocus (s.app ⊤ (unitSectionsEquiv ⊤ 1)) ↔ z ∉ {y}
    rw [mem_generatingLocus, generatesAt_iff_mem_compl_support]
    change z ∉ (s.zeroLocus.support : Set E) ↔ _
    rw [hsupport]
  have hW₁ : y ∈ W ⟨1⟩ := mem_generatingLocus.mpr ht
  have hW : ⨆ i, W i = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    by_cases hz : z = y
    · exact Opens.mem_iSup.mpr ⟨⟨1⟩, hz ▸ hW₁⟩
    · refine Opens.mem_iSup.mpr ⟨⟨0⟩, ?_⟩
      change z ∈ (W ⟨0⟩ : Set E)
      simpa only [hW₀, Set.mem_compl_iff, Set.mem_singleton_iff] using hz
  obtain ⟨φ, hφ, ε, hε, hcoord⟩ :=
    ProjectiveSpace.exists_hom_twistRestrict σ W
      (fun i ↦ isFreeGenerator_generatingLocus (σ i)) p hW
  have hpre :
      W ⟨0⟩ = φ ⁻¹ᵁ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) ⟨0⟩ :=
    ProjectiveSpace.generatingLocus_eq_preimage_standardOpen ε hcoord _
  have hJne : s.zeroLocus ≠ ⊥ := fun h ↦ hs ((Hom.zeroLocus_eq_bot_iff s).mp h)
  have hex : ∃ z, z ∈ W ⟨0⟩ := by
    by_contra! h
    apply hJne
    apply Scheme.IdealSheafData.support_eq_top_iff.mp
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz := h z
    change z ∉ generatingLocus (s.app ⊤ (unitSectionsEquiv ⊤ 1)) at hz
    rw [mem_generatingLocus, generatesAt_iff_mem_compl_support] at hz
    exact not_not.mp hz
  obtain ⟨z, hz⟩ := hex
  have hy : y ∉ W ⟨0⟩ := by
    change y ∉ (W ⟨0⟩ : Set E)
    simp [hW₀]
  refine ⟨φ, hφ, ⟨y, z, fun he ↦ hy ?_⟩, ⟨asIso ε⟩⟩
  rw [hpre] at hz ⊢
  change φ z ∈ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) ⟨0⟩ at hz
  change φ y ∈ ProjectiveSpace.standardOpen (ULift.{u} (Fin 2)) (Spec (.of k)) ⟨0⟩
  exact he.symm ▸ hz

/-- A proper integral curve of genus zero over its field of constants, equipped
with an invertible module of degree one, is isomorphic to the projective line with
that module identified with the pullback of `𝒪(1)`. -/
theorem exists_iso_projectiveLine_of_genus_zero_degree_one {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] (hdim : topologicalKrullDim E ≤ 1)
    (hg : E.arithmeticGenus k = 0) (L : E.Modules) [L.IsInvertible] (hd : L.degree k = 1) :
    ∃ e : E ≅ ProjectiveLine (Spec (.of k)),
      e.hom ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = E ↘ Spec (.of k) ∧
      Nonempty (ProjectiveSpace.twistRestrict e.hom 1 ≅ L) := by
  let S := Spec (.of k)
  let P := ProjectiveLine S
  let p := E ↘ S
  obtain ⟨φ, hφ, hnc, ⟨eL⟩⟩ := exists_projectiveLine_twistRestrict hdim hg L hd
  obtain ⟨hfinite, hflat⟩ := isFinite_flat_projectiveLine_of_nonconstant p hdim φ hφ hnc
  let s := ProjectiveLine.infinity S
  have hs : s ≫ P ↘ S = 𝟙 S := ProjectiveLine.infinity_over
  let t : (P ↘ S).fieldPoints k := ⟨s, by simpa using hs⟩
  have hinf : s.ker.IsInvertible := Scheme.Hom.isInvertible_ker_fieldPoints t
  let J := s.ker.comap φ
  have hJ : J.IsInvertible := hinf.comap_of_flat φ
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ S)
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (P ↘ S)
  have : IsNoetherian P := ⟨⟩
  have := hinf.isInvertible_dual_toModules
  obtain ⟨eI⟩ := Scheme.Pic.nonempty_iso_of_ofIsInvertible_eq
    (ProjectiveLine.infinity_picard S hinf)
  obtain ⟨eJ⟩ := hinf.nonempty_dual_toModules_comap_iso φ
  let e : J.toModulesᵛ ≅ L := eJ ≪≫ (Scheme.Modules.pullback φ).mapIso eI ≪≫ eL
  have hdJ : J.toModulesᵛ.degree k = 1 := (degree_congr k e).trans hd
  have : IsClosedImmersion s := isClosedImmersion_of_comp_eq_id (P ↘ S) s hs
  let f := Limits.pullback.fst φ s
  let g := Limits.pullback.snd φ s
  have hker : f.ker = J := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion s φ
  have : IsClosedImmersion f := inferInstanceAs (IsClosedImmersion (Limits.pullback.fst φ s))
  let i : Limits.pullback φ s ≅ J.subscheme := asIso f.toImage ≪≫
    eqToIso (congrArg Scheme.IdealSheafData.subscheme hker)
  have hi : i.hom ≫ J.subschemeι = f := by
    have heq {I J : E.IdealSheafData} (h : I = J) :
        (eqToIso (congrArg Scheme.IdealSheafData.subscheme h)).hom ≫ J.subschemeι = I.subschemeι := by
      subst J
      simp
    exact (Category.assoc _ _ _).trans ((congrArg (fun h ↦ f.toImage ≫ h) (heq hker)).trans
      f.toImage_imageι)
  have hcomm : i.hom ≫ J.subschemeι ≫ p = g := by
    have hφ' : φ ≫ P ↘ S = p := hφ
    rw [← Category.assoc, hi, ← hφ']
    change pullback.fst φ s ≫ φ ≫ P ↘ S = pullback.snd φ s
    rw [pullback.condition_assoc, hs, Category.comp_id]
  have : IsFinite (J.subschemeι ≫ p) := by
    rw [← Iso.inv_hom_id_assoc i (J.subschemeι ≫ p), hcomm]
    infer_instance
  have hr : (J.subschemeι ≫ p).finrankΓ = 1 := by
    have h := degree_dual_toModules_eq_finrankΓ p J hJ
    exact_mod_cast h.symm.trans hdJ
  have hg1 : g.finrankΓ = 1 :=
    (Scheme.Hom.finrankΓ_eq_of_iso g (J.subschemeι ≫ p) i (Iso.refl _) (by simpa using hcomm)).trans hr
  have : IsIso φ := isIso_projectiveLine_of_finrankΓ_pullback_infinity_eq_one φ hg1
  exact ⟨asIso φ, hφ, ⟨eL⟩⟩

/-- A projective-line isomorphism associated to a degree-one line bundle,
together with its compatibility with the base and the twist. -/
noncomputable def projectiveLineIsoOfDegreeOne {k : Type u} [Field k]
    {E : Scheme.{u}} [IsIntegral E] [E.Over (Spec (.of k))] [IsProper (E ↘ Spec (.of k))]
    [Scheme.GlobalSectionsBijective k E] (hdim : topologicalKrullDim E ≤ 1)
    (hg : E.arithmeticGenus k = 0) (L : E.Modules) [L.IsInvertible] (hd : L.degree k = 1) :
    {e : E ≅ ProjectiveLine (Spec (.of k)) //
      e.hom ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = E ↘ Spec (.of k) ∧
      Nonempty (ProjectiveSpace.twistRestrict e.hom 1 ≅ L)} :=
  let h := exists_iso_projectiveLine_of_genus_zero_degree_one hdim hg L hd
  ⟨h.choose, h.choose_spec⟩

end Langlands.AbelianScheme

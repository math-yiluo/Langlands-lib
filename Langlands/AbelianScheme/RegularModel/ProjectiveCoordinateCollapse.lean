import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.LinearCombination
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.ChartBoundary
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.Canonical
import WeilConjectures.AlgebraicGeometry.Modules.SectionAvoidance

/-! # Adding a coordinate to a projective linear system -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules Scheme.IdealSheafData ProjectiveSpace

variable {X S : Scheme.{u}} {m : Type u}

private theorem appLE_coordRatio_eq_zero {n : Type u} [IsReduced X]
    (f : X ⟶ ℙ(n; S)) (i j : n) (hi : f ⁻¹ᵁ standardOpen n S i = ⊤)
    (hj : f ⁻¹ᵁ standardOpen n S j = ⊥) :
    f.appLE (standardOpen n S i) ⊤ hi.ge (coordRatio n S i j) = 0 := by
  have h := Scheme.preimage_basicOpen f (coordRatio n S i j)
  rw [basicOpen_coordRatio, Scheme.Hom.preimage_inf] at h
  have h₀ := eq_zero_of_basicOpen_eq_bot _ (h.symm.trans (by rw [hj, inf_bot_eq]))
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply, h₀, map_zero]

/-- The projective section with only the coordinate `none` nonzero. -/
noncomputable def lastCoordinateSection (m : Type u) (S : Scheme.{u}) :
    S ⟶ ℙ(Option m; S) :=
  homOfSections (𝟙 S) (fun j : Option m ↦ j.elim 1 (fun _ ↦ 0))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨none, rfl⟩) isUnit_one)

@[reassoc, simp]
theorem lastCoordinateSection_over :
    lastCoordinateSection m S ≫ ℙ(Option m; S) ↘ S = 𝟙 S :=
  homOfSections_over _ _ _

@[simp]
theorem lastCoordinateSection_preimage_none :
    lastCoordinateSection m S ⁻¹ᵁ standardOpen (Option m) S none = ⊤ := by
  rw [lastCoordinateSection, homOfSections_preimage_standardOpen]
  exact S.basicOpen_one

@[simp]
theorem lastCoordinateSection_preimage_some (i : m) :
    lastCoordinateSection m S ⁻¹ᵁ standardOpen (Option m) S (some i) = ⊥ := by
  rw [lastCoordinateSection, homOfSections_preimage_standardOpen]
  exact S.basicOpen_zero ⊤

/-- A morphism from a reduced scheme missing all the charts with index `some i`
is the last coordinate section composed with the structure morphism. -/
theorem eq_lastCoordinateSection_of_preimage_some_eq_bot [IsAffine S] [IsReduced X]
    (f : X ⟶ ℙ(Option m; S)) (hf : ∀ i : m, f ⁻¹ᵁ standardOpen (Option m) S (some i) = ⊥) :
    f = (f ≫ ℙ(Option m; S) ↘ S) ≫ lastCoordinateSection m S := by
  let g := (f ≫ ℙ(Option m; S) ↘ S) ≫ lastCoordinateSection m S
  have hnone : f ⁻¹ᵁ standardOpen (Option m) S none = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_standardOpen (Option m) S).ge
      (show f x ∈ (⊤ : (ℙ(Option m; S)).Opens) from trivial))
    cases i with
    | none => exact hi
    | some i =>
      have : x ∈ f ⁻¹ᵁ standardOpen (Option m) S (some i) := hi
      rw [hf i] at this
      exact False.elim this
  have hg : g ⁻¹ᵁ standardOpen (Option m) S none = ⊤ := by simp [g]
  refine hom_ext_of_preimage_standardOpen_eq_top none hnone hg (by simp) fun j ↦ ?_
  cases j with
  | none => rw [coordRatio_self, map_one, map_one]
  | some i =>
    rw [appLE_coordRatio_eq_zero f none (some i) hnone (hf i),
      appLE_coordRatio_eq_zero g none (some i) hg (by simp [g])]

/-- The section obtained by applying `μ` to `s` generates at a point exactly
when `s` generates and the point is off the zero scheme of `μ`. -/
theorem generatesAt_app_iff {A M : X.Modules} [A.IsInvertible] [M.IsInvertible]
    (μ : A ⟶ M) (s : Γ(A, ⊤)) (x : X) :
    GeneratesAt (μ.app ⊤ s) x ↔ GeneratesAt s x ∧ x ∉ (μ.zeroLocus.support : Set X) := by
  have := IsInvertible.sheafOfModules_isInvertible A
  have := IsInvertible.sheafOfModules_isInvertible M
  obtain ⟨W, hx, -, ⟨a, ha⟩, b, hb⟩ := exists_isFreeGenerator₂ A M (Opens.mem_top x)
  obtain ⟨r, hr⟩ := ha.exists_smul_eq (A.presheaf.map (homOfLE le_top).op s)
  obtain ⟨v, hv⟩ := hb.exists_smul_eq (μ.app W.1 a)
  have heq : M.presheaf.map (homOfLE (le_top : W.1 ≤ ⊤)).op (μ.app ⊤ s) = (r * v) • b := by
    rw [← Hom.app_presheaf_map, ← hr, Hom.app_smul, ← hv, mul_smul]
  rw [generatesAt_iff_mem_basicOpen hb heq hx, generatesAt_iff_mem_basicOpen ha hr.symm hx,
    X.basicOpen_mul]
  have hμ : x ∈ μ.zeroLocus.support ↔ x ∉ X.basicOpen v := by
    rw [mem_support_iff_of_mem hx, Hom.ideal_zeroLocus μ W ha hb hv.symm,
      X.zeroLocus_span, X.mem_zeroLocus_iff]
    simp
  change (x ∈ X.basicOpen r ∧ x ∈ X.basicOpen v) ↔
    (x ∈ X.basicOpen r ∧ x ∉ μ.zeroLocus.support)
  tauto

/-- The old coordinate ratios of the enlarged linear system agree with the
ratios of the original map on each old chart. -/
private theorem appLE_oldRatio_eq {A M : X.Modules} [A.IsInvertible] [M.IsInvertible]
    (μ : A ⟶ M) {a : X ⟶ ℙ(m; S)} {f : X ⟶ ℙ(Option m; S)}
    {u : m → Γ(A, ⊤)} {v : Option m → Γ(M, ⊤)}
    (εa : twistRestrict a 1 ⟶ A) [IsIso εa] (εf : twistRestrict f 1 ⟶ M) [IsIso εf]
    (ha : ∀ i, εa.app _ (pullbackSection a (twistOneSection m S i)) =
      A.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ≤ ⊤)).op (u i))
    (hf : ∀ i, εf.app _ (pullbackSection f (twistOneSection (Option m) S i)) =
      M.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ ⊤ ≤ ⊤)).op (v i))
    (hv : ∀ i, v (some i) = μ.app ⊤ (u i)) (i j : m)
    (hle : f ⁻¹ᵁ standardOpen (Option m) S (some i) ≤ a ⁻¹ᵁ standardOpen m S i) :
    a.appLE (standardOpen m S i) _ hle (coordRatio m S i j) =
      f.app (standardOpen (Option m) S (some i)) (coordRatio (Option m) S (some i) (some j)) := by
  let W := f ⁻¹ᵁ standardOpen (Option m) S (some i)
  have hr := congrArg (A.presheaf.map (homOfLE hle).op)
    (map_eq_coordRatio_smul_of_twistRestrict_iso εa ha i j)
  rw [presheaf_map_homOfLE_map_homOfLE, Scheme.Modules.map_smul,
    presheaf_map_homOfLE_map_homOfLE] at hr
  have hr' := congrArg (μ.app W) hr
  rw [Hom.app_presheaf_map, Hom.app_smul, Hom.app_presheaf_map, ← hv, ← hv] at hr'
  have h := (isFreeGenerator_of_twistRestrict_iso εf hf (some i)).smul_left_injective
    (hr'.symm.trans (map_eq_coordRatio_smul_of_twistRestrict_iso εf hf (some i) (some j)))
  rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at h
  exact h

/-- On the open covered by the old coordinate charts, the new map is a
monomorphism if the old map is a monomorphism. -/
theorem mono_on_oldCoordinates [IsAffine S] {A M : X.Modules} [A.IsInvertible] [M.IsInvertible]
    (μ : A ⟶ M) {a : X ⟶ ℙ(m; S)} [Mono a] {f : X ⟶ ℙ(Option m; S)}
    {u : m → Γ(A, ⊤)} {v : Option m → Γ(M, ⊤)}
    (εa : twistRestrict a 1 ⟶ A) [IsIso εa] (εf : twistRestrict f 1 ⟶ M) [IsIso εf]
    (ha : ∀ i, εa.app _ (pullbackSection a (twistOneSection m S i)) =
      A.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ≤ ⊤)).op (u i))
    (hf : ∀ i, εf.app _ (pullbackSection f (twistOneSection (Option m) S i)) =
      M.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ ⊤ ≤ ⊤)).op (v i))
    (hv : ∀ i, v (some i) = μ.app ⊤ (u i))
    (hbase : a ≫ ℙ(m; S) ↘ S = f ≫ ℙ(Option m; S) ↘ S) :
    Mono ((⨆ i : m, f ⁻¹ᵁ standardOpen (Option m) S (some i)).ι ≫ f) := by
  let B (i : m) := f ⁻¹ᵁ standardOpen (Option m) S (some i)
  let U := ⨆ i, B i
  have hle (i : m) : B i ≤ a ⁻¹ᵁ standardOpen m S i := by
    intro x hx
    rw [show B i = generatingLocus (v (some i)) from
      (generatingLocus_eq_preimage_standardOpen εf hf (some i)).symm,
      mem_generatingLocus, hv, generatesAt_app_iff] at hx
    rw [← generatingLocus_eq_preimage_standardOpen εa ha i, mem_generatingLocus]
    exact hx.1
  refine ⟨fun {T} s t hst ↦ ?_⟩
  let s' := s ≫ U.ι
  let t' := t ≫ U.ι
  have hst' : s' ≫ f = t' ≫ f := by simpa only [s', t', Category.assoc] using hst
  apply (cancel_mono (U.ι ≫ a)).mp
  change s ≫ U.ι ≫ a = t ≫ U.ι ≫ a
  rw [← Category.assoc, ← Category.assoc]
  let V (i : m) := s' ⁻¹ᵁ B i
  have hV : ⨆ i, V i = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (s x).2
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  refine Scheme.Opens.hom_ext_of_iSup_eq_top V hV _ _ fun i ↦ ?_
  let s₀ := (V i).ι ≫ s'
  let t₀ := (V i).ι ≫ t'
  have he : s₀ ≫ f = t₀ ≫ f := by simp only [s₀, t₀, Category.assoc, hst']
  have hs : ⊤ ≤ s₀ ⁻¹ᵁ B i := fun x _ ↦ x.2
  have ht : ⊤ ≤ t₀ ⁻¹ᵁ B i := by
    simpa only [B, ← Scheme.Hom.comp_preimage, he] using hs
  have hs₁ := hs.trans (s₀.preimage_mono (hle i))
  have ht₁ := ht.trans (t₀.preimage_mono (hle i))
  change s₀ ≫ a = t₀ ≫ a
  refine hom_ext_of_preimage_standardOpen_eq_top i (eq_top_iff.mpr hs₁) (eq_top_iff.mpr ht₁)
    (by simpa only [Category.assoc, hbase] using congrArg (fun h ↦ h ≫ ℙ(Option m; S) ↘ S) he)
    fun j ↦ ?_
  have hratio := appLE_oldRatio_eq μ εa εf ha hf hv i j (hle i)
  have hratio' (v : (V i).toScheme ⟶ X) (hv' : ⊤ ≤ v ⁻¹ᵁ B i) :
      (v ≫ a).appLE (standardOpen m S i) ⊤ (hv'.trans (v.preimage_mono (hle i)))
        (coordRatio m S i j) =
      (v ≫ f).appLE (standardOpen (Option m) S (some i)) ⊤ hv'
        (coordRatio (Option m) S (some i) (some j)) := by
    rw [← Scheme.Hom.appLE_comp_appLE v a _ (B i) _ (hle i) hv', CommRingCat.comp_apply,
      hratio, Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  refine (hratio' s₀ hs).trans (?_ : _ = _)
  refine Eq.trans ?_ (hratio' t₀ ht).symm
  exact congrArg (fun k : Γ(ℙ(Option m; S), standardOpen (Option m) S (some i)) ⟶
    Γ((V i).toScheme, ⊤) ↦ k (coordRatio (Option m) S (some i) (some j)))
    (Scheme.Hom.appLE_eq_of_eq he _ _ _)

end Langlands.AbelianScheme

import Langlands.AbelianScheme.RegularModel.CartierTwistCohomology
import Langlands.AbelianScheme.RegularModel.ProjectiveCoordinateCollapse
import WeilConjectures.AlgebraicGeometry.Modules.AffineComplement
import WeilConjectures.AlgebraicGeometry.Modules.VeryAmple
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # The projective image that collapses a Cartier divisor -/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

open Scheme.Modules ProjectiveSpace

/-- A proper surjective map over `S` which is an isomorphism away from one
closed point and whose fibre there has support equal to the specified closed
subscheme of the source. -/
structure CurveCollapse {S X E : Scheme.{u}} (x : X ⟶ S) (j : E ⟶ X) where
  target : Scheme.{u}
  structureMap : target ⟶ S
  hom : X ⟶ target
  point : target
  isClosed : IsClosed ({point} : Set target)
  over_base : hom ≫ structureMap = x
  isProper : IsProper structureMap
  surjective : Surjective hom
  preimage_point : hom ⁻¹' {point} = Set.range j
  isIso_compl : IsIso (hom ∣_ ⟨{point}ᶜ, isClosed.isOpen_compl⟩)

/-- Suppose a positive Cartier twist of a very ample bundle has a section
which generates at every point of the divisor. If the reduced divisor lies
over a closed point of the affine base, the new linear system gives a
proper collapse to its scheme-theoretic image. -/
theorem nonempty_curveCollapse_of_cartierTwist {X S : Scheme.{u}} [IsAffine S] [IsReduced X]
    (x : X ⟶ S) [IsProper x] (J : X.IdealSheafData) (hJ : J.IsInvertible)
    [IsReduced J.subscheme] [Nonempty J.subscheme] (q : S) (hq : IsClosed ({q} : Set S))
    (hvert : ∀ a : J.subscheme, x (J.subschemeι a) = q)
    (A : X.Modules) (hA : IsVeryAmple x A) (d : ℕ) (hd : 0 < d)
    (t : Γ(J.toModulesᵛ.tensorPow d ⊗ A, ⊤)) (ht : ∀ a : J.subscheme, GeneratesAt t (J.subschemeι a)) :
    Nonempty (CurveCollapse x J.subschemeι) := by
  classical
  have := hA.isInvertible
  have := hJ.isInvertible_dual_toModules
  let L := J.toModulesᵛ
  let M := L.tensorPow d ⊗ A
  have := IsInvertible.sheafOfModules_isInvertible A
  have := IsInvertible.sheafOfModules_isInvertible L
  have := IsInvertible.sheafOfModules_isInvertible (L.tensorPow d)
  have := IsInvertible.sheafOfModules_isInvertible M
  have := IsInvertible.sheafOfModules_isInvertible (𝟙_ X.Modules)
  obtain ⟨m, a, hm, ha, hax, ⟨εa⟩⟩ := hA
  have := ha
  have := hm
  let u (i : m) : Γ(A, ⊤) := εa.hom.app ⊤ (pullbackTopSection a (twistOneSection m S i))
  have hcoordA (i : m) : εa.hom.app _ (pullbackSection a (twistOneSection m S i)) =
      A.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ≤ ⊤)).op (u i) := by
    dsimp only [u]
    rw [← Hom.app_presheaf_map, pullbackTopSection_map]
    congr 2
    simp
  obtain ⟨s, hs⟩ := hJ.exists_zeroLocus_eq
  let s' := tensorPowSection s d
  let μ : A ⟶ M := (λ_ A).inv ≫ (s' ▷ A)
  have hμ : μ.zeroLocus.support.compl = J.support.compl := by
    rw [Hom.zeroLocus_eq_of_arrowIso μ (s' ▷ A)
        (Arrow.isoMk (λ_ A).symm (Iso.refl _) (by simp [μ])),
      Hom.zeroLocus_whiskerRight, compl_support_zeroLocus_tensorPowSection L s hd, hs]
  let v : Option m → Γ(M, ⊤) := fun i ↦ i.elim t (fun j ↦ μ.app ⊤ (u j))
  let W := fun i ↦ generatingLocus (v i)
  have hW (i : m) : W (some i) = a ⁻¹ᵁ standardOpen m S i ⊓ J.support.compl := by
    rw [← generatingLocus_eq_preimage_standardOpen εa.hom hcoordA, ← hμ]
    ext z
    change z ∈ generatingLocus (μ.app ⊤ (u i)) ↔
      z ∈ generatingLocus (u i) ∧ z ∈ μ.zeroLocus.support.compl
    rw [mem_generatingLocus, generatesAt_app_iff, mem_generatingLocus]
    exact Iff.rfl
  have hcover : ⨆ i, W i = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    by_cases hz : z ∈ (J.support : Set X)
    · rw [← J.range_subschemeι] at hz
      obtain ⟨p, rfl⟩ := hz
      exact Opens.mem_iSup.mpr ⟨none, mem_generatingLocus.mpr (ht p)⟩
    · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_standardOpen m S).ge
        (Opens.mem_top (a z)))
      exact Opens.mem_iSup.mpr ⟨some i, (hW i).symm ▸ ⟨hi, hz⟩⟩
  obtain ⟨f, hfx, εf, hεf, hcoordF⟩ := exists_hom_twistRestrict v W
    (fun i ↦ isFreeGenerator_generatingLocus (v i)) x hcover
  have := hεf
  have hpre i : W i = f ⁻¹ᵁ standardOpen (Option m) S i :=
    generatingLocus_eq_preimage_standardOpen εf hcoordF i
  have hprem : (⨆ i : m, f ⁻¹ᵁ standardOpen (Option m) S (some i)) = J.support.compl := by
    refine le_antisymm (iSup_le fun i ↦ ?_) ?_
    · rw [← hpre, hW]
      exact inf_le_right
    · intro z hz
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((iSup_standardOpen m S).ge (Opens.mem_top (a z)))
      refine Opens.mem_iSup.mpr ⟨i, ?_⟩
      rw [← hpre, hW]
      exact ⟨hi, hz⟩
  have hm' : Mono (Scheme.Opens.ι J.support.compl ≫ f) := by
    rw [← hprem]
    exact mono_on_oldCoordinates μ εa.hom εf hcoordA hcoordF (fun _ ↦ rfl) (hax.trans hfx.symm)
  let P := ℙ(Option m; S)
  let p := (P ↘ S)
  let j := J.subschemeι
  let w := lastCoordinateSection m S q
  have hE (i : m) : (j ≫ f) ⁻¹ᵁ standardOpen (Option m) S (some i) = ⊥ := by
    rw [Scheme.Hom.comp_preimage, ← hpre, hW]
    refine eq_bot_iff.mpr fun a ha ↦ ?_
    exact ha.2 (J.range_subschemeι ▸ Set.mem_range_self a)
  have hconst := eq_lastCoordinateSection_of_preimage_some_eq_bot (j ≫ f) hE
  have hw (a : J.subscheme) : f (j a) = w := by
    have he : f (j a) = lastCoordinateSection m S ((ℙ(Option m; S) ↘ S) (f (j a))) := by
      have h₀ := congrArg (fun g : J.subscheme ⟶ P ↦ g a) hconst
      simpa only [Scheme.Hom.comp_apply] using h₀
    have hp : (ℙ(Option m; S) ↘ S) (f (j a)) = q := by
      have h₁ : (f ≫ ℙ(Option m; S) ↘ S) (j a) = q := by
        rw [hfx]
        exact hvert a
      simpa only [Scheme.Hom.comp_apply] using h₁
    calc f (j a) = lastCoordinateSection m S ((ℙ(Option m; S) ↘ S) (f (j a))) := he
      _ = w := by rw [hp]
  have hfw : f ⁻¹' {w} = Set.range j := by
    refine Set.Subset.antisymm ?_ (by rintro _ ⟨a, rfl⟩; exact hw a)
    intro z hz
    rw [J.range_subschemeι]
    by_contra hn
    have hz' : z ∈ ⨆ i : m, f ⁻¹ᵁ standardOpen (Option m) S (some i) := hprem.symm ▸ hn
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz'
    have he : f z = w := hz
    have h' : f z ∈ standardOpen (Option m) S (some i) := hi
    rw [he] at h'
    have h'' : q ∈ lastCoordinateSection m S ⁻¹ᵁ standardOpen (Option m) S (some i) := h'
    rw [lastCoordinateSection_preimage_some] at h''
    simp at h''
  have : IsClosedImmersion (lastCoordinateSection m S ≫ ℙ(Option m; S) ↘ S) := by
    rw [lastCoordinateSection_over]
    infer_instance
  have : IsClosedImmersion (lastCoordinateSection m S) :=
    IsClosedImmersion.of_comp _ (ℙ(Option m; S) ↘ S)
  have hwclosed : IsClosed ({w} : Set P) := by
    simpa only [w, Set.image_singleton] using (lastCoordinateSection m S).isClosedMap _ hq
  have : IsProper (f ≫ p) := hfx.symm ▸ (inferInstance : IsProper x)
  have : IsProper f := IsProper.of_comp f p
  let g := f.toImage
  let y := f.imageι ≫ p
  have hg : g ≫ y = x := by rw [← Category.assoc, Scheme.Hom.toImage_imageι, hfx]
  have : IsProper y := inferInstanceAs (IsProper (f.imageι ≫ p))
  have : IsProper (f.toImage ≫ f.imageι) := by
    rw [Scheme.Hom.toImage_imageι]
    infer_instance
  have : IsProper g := IsProper.of_comp f.toImage f.imageι
  have : Surjective g := inferInstanceAs (Surjective f.toImage)
  have : IsReduced f.image := IsSchemeTheoreticallyDominant.isReduced g
  let z := g (j (Classical.arbitrary J.subscheme))
  have hz : f.imageι z = w := by
    show (f.toImage ≫ f.imageι) (j (Classical.arbitrary J.subscheme)) = w
    rw [Scheme.Hom.toImage_imageι]
    exact hw _
  have hzclosed : IsClosed ({z} : Set f.image) := by
    have he : f.imageι ⁻¹' ({w} : Set P) = {z} := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← hz]
      exact f.imageι.isClosedEmbedding.injective.eq_iff
    rw [← he]
    exact hwclosed.preimage f.imageι.continuous
  have hgz : g ⁻¹' {z} = Set.range j := by
    rw [← hfw]
    ext a
    change g a = z ↔ f a = w
    rw [← hz, ← f.imageι.isClosedEmbedding.injective.eq_iff, ← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι]
  let V : f.image.Opens := ⟨{z}ᶜ, hzclosed.isOpen_compl⟩
  have hV : g ⁻¹ᵁ V = J.support.compl := Opens.ext (by
    rw [show (g ⁻¹ᵁ V : Set X) = (g ⁻¹' {z})ᶜ from rfl, hgz, J.range_subschemeι]; rfl)
  have : Mono ((g ∣_ V) ≫ V.ι ≫ f.imageι) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Scheme.Hom.toImage_imageι, hV]
    exact hm'
  have : Mono (g ∣_ V) := mono_of_mono (g ∣_ V) (V.ι ≫ f.imageι)
  have : IsClosedImmersion (g ∣_ V) := (IsClosedImmersion.iff_isProper_and_mono (f := g ∣_ V)).mpr ⟨inferInstance, inferInstance⟩
  have : Surjective (g ∣_ V) := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict g V).flip inferInstance
  exact ⟨⟨f.image, y, g, z, hzclosed, hg, inferInstance, inferInstance, hgz,
    isIso_of_isClosedImmersion_of_surjective (g ∣_ V)⟩⟩

end Langlands.AbelianScheme

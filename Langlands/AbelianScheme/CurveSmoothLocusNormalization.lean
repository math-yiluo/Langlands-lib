import Langlands.AbelianScheme.SmoothLocusNormalization
import WeilConjectures.AlgebraicGeometry.Morphisms.RelativeNormalizationNormalStalks
import WeilConjectures.AlgebraicGeometry.Regular
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Finite
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import WeilConjectures.Mathlib.AlgebraicGeometry.Normalization
import WeilConjectures.Mathlib.Topology.KrullDimension

/-! # Normalization of a reduced curve in its smooth locus -/

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

private theorem isFinite_fromNormalization_of_finite_coproduct
    {I : Type v} [Finite I] {U : I → Scheme.{u}} {X Y : Scheme.{u}}
    (a : ∀ i, U i ⟶ X) [IsIso (Sigma.desc a)] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    [∀ i, QuasiCompact (a i ≫ f)] [∀ i, QuasiSeparated (a i ≫ f)]
    [∀ i, IsFinite (a i ≫ f).fromNormalization] : IsFinite f.fromNormalization := by
  let N (i : I) := (a i ≫ f).normalization
  let q : (∐ N) ⟶ Y := Sigma.desc fun i ↦ (a i ≫ f).fromNormalization
  let t : (∐ U) ⟶ (∐ N) := Sigma.desc fun i ↦ (a i ≫ f).toNormalization ≫ Sigma.ι N i
  have ht : t ≫ q = Sigma.desc a ≫ f := by
    apply Sigma.hom_ext
    intro i
    simp [t, q]
  let b : f.normalization ⟶ (∐ N) := f.normalizationDesc (inv (Sigma.desc a) ≫ t) q (by
    rw [Category.assoc, ht, IsIso.inv_hom_id_assoc])
  let c : (∐ N) ⟶ f.normalization := Sigma.desc fun i ↦
    (a i ≫ f).normalizationDesc (a i ≫ f.toNormalization) f.fromNormalization (by simp)
  have hb : b ≫ q = f.fromNormalization := Scheme.Hom.normalizationDesc_comp ..
  have hc : c ≫ f.fromNormalization = q := by
    apply Sigma.hom_ext
    intro i
    simp [c, q, Scheme.Hom.normalizationDesc_comp]
  have htb : f.toNormalization ≫ b = inv (Sigma.desc a) ≫ t :=
    Scheme.Hom.toNormalization_normalizationDesc ..
  have htc : t ≫ c = Sigma.desc a ≫ f.toNormalization := by
    apply Sigma.hom_ext
    intro i
    simp [t, c, Scheme.Hom.toNormalization_normalizationDesc]
  have hbc : b ≫ c = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization
    · rw [← Category.assoc, htb, Category.assoc, htc, IsIso.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc, hc, hb]
    · exact Category.id_comp _
  have hcb : c ≫ b = 𝟙 _ := by
    have h : t ≫ (c ≫ b) = t := by
      rw [← Category.assoc, htc, Category.assoc, htb, IsIso.hom_inv_id_assoc]
    apply Sigma.hom_ext
    intro i
    apply Scheme.Hom.normalization.hom_ext _ _ _ q
    · have h' := congrArg (Sigma.ι U i ≫ ·) h
      simpa only [t, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc,
        Category.comp_id] using h'
    · rw [Category.assoc, Category.assoc, hb, hc, Sigma.ι_comp_desc]
    · simp [q]
  have : IsIso b := ⟨⟨c, hbc, hcb⟩⟩
  rw [← hb]
  infer_instance

private theorem isIso_sigmaDesc_of_disjoint_cover {I : Type v} [Small.{u} I] {X : Scheme.{u}}
    (U : I → X.Opens) (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hcover : ⨆ i, U i = ⊤) : IsIso (Sigma.desc fun i ↦ (U i).ι) := by
  let a := Sigma.desc fun i ↦ (U i).ι
  have : IsOpenImmersion a := isOpenImmersion_sigmaDesc _ _ (by
    intro i j hij
    simp only [Function.onFun, Scheme.Opens.range_ι]
    exact Opens.coe_disjoint.mpr (hdisj hij))
  have ha : Function.Surjective a := by
    intro x
    have hx : x ∈ ⨆ i, U i := hcover ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    let y : (U i).toScheme := ⟨x, hi⟩
    refine ⟨Sigma.ι (fun i ↦ (U i).toScheme) i y, ?_⟩
    change (Sigma.ι (fun i ↦ (U i).toScheme) i ≫ a) y = x
    rw [Sigma.ι_comp_desc]
    rfl
  have : Epi a.base := (TopCat.epi_iff_surjective _).mpr ha
  exact IsOpenImmersion.isIso a

/-- A disjoint open cover identifies the scheme with the coproduct of its members. -/
def sigmaIsoOfDisjointOpenCover {I : Type v} [Small.{u} I] {X : Scheme.{u}} (U : I → X.Opens)
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j))) (hcover : ⨆ i, U i = ⊤) :
    (∐ fun i ↦ (U i).toScheme) ≅ X :=
  letI := isIso_sigmaDesc_of_disjoint_cover U hdisj hcover
  asIso (Sigma.desc fun i ↦ (U i).ι)

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of k)) [IsProper p] [LocallyOfFinitePresentation p] [IsLocallyNoetherian X]

local notation "j" => p.smoothLocus.ι
local notation "N" => smoothLocusNormalization p
local notation "ν" => fromSmoothLocusNormalization p

private theorem smooth_smoothLocus : Smooth (j ≫ p) := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← (j).preimage_smoothLocus_eq p, Scheme.Opens.ι_preimage_self]

/-- The relative normalization of a proper scheme over a field in its smooth locus
is finite over the original scheme. -/
theorem isFinite_fromSmoothLocusNormalization_of_isProper : IsFinite ν := by
  have : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  have : Smooth (j ≫ p) := smooth_smoothLocus p
  have : IsLocallyNoetherian p.smoothLocus.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  have : NoetherianSpace p.smoothLocus.toScheme := (j).isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian p.smoothLocus.toScheme := {}
  have : IsRegular p.smoothLocus.toScheme := IsRegular.of_smooth (j ≫ p)
  obtain ⟨n, U, -, hdisj, hcover, hU⟩ := IsRegular.exists_isClopen_isIntegral p.smoothLocus.toScheme
  let a (i : Fin n) := (U i).ι
  have : IsIso (Sigma.desc a) := isIso_sigmaDesc_of_disjoint_cover U hdisj hcover
  have (i : Fin n) : IsIntegral (U i).toScheme := (hU i).1
  have (i : Fin n) : IsFinite (a i ≫ j).fromNormalization :=
    (a i ≫ j).isFinite_fromNormalization p
  exact isFinite_fromNormalization_of_finite_coproduct a j

/-- The finite normalization in the smooth locus of a reduced proper curve over a
perfect field is surjective, has dimension at most one, and is smooth over the field. -/
theorem curveSmoothLocusNormalization_properties [PerfectField k] [IsReduced X]
    (hdim : topologicalKrullDim X ≤ 1) : IsFinite ν ∧ Surjective ν ∧
      topologicalKrullDim N ≤ 1 ∧ Smooth (ν ≫ p) := by
  have : IsFinite ν := isFinite_fromSmoothLocusNormalization_of_isProper p
  have hd : Dense (Set.range (j).base) := by
    change Dense (Set.range (j))
    rw [Scheme.Opens.range_ι]
    exact p.dense_smoothLocus_of_perfectField
  have hν : Dense (Set.range (ν).base) := hd.mono (by
    rintro x ⟨y, rfl⟩
    exact ⟨(j).toNormalization y, by
      change (ν) ((j).toNormalization y) = (j) y
      rw [← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]⟩)
  haveI : IsDominant ν := ⟨hν⟩
  have hs : Surjective ν :=
    surjective_of_isDominant_of_isClosed_range (ν) (ν).isClosedMap.isClosed_range
  have hdN : topologicalKrullDim N ≤ 1 :=
    (topologicalKrullDim_le_of_continuous (ν).continuous
      fun _ _ ↦ (ν).eq_of_specializes_of_apply_eq).trans hdim
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ p)
  have : Smooth (j ≫ p) := smooth_smoothLocus p
  have : IsLocallyNoetherian p.smoothLocus.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (j ≫ p)
  have : IsRegular p.smoothLocus.toScheme := IsRegular.of_smooth (j ≫ p)
  have hstalk (x : p.smoothLocus.toScheme) :
      IsDomain (p.smoothLocus.toScheme.presheaf.stalk x) ∧
        IsIntegrallyClosed (p.smoothLocus.toScheme.presheaf.stalk x) :=
    ⟨inferInstance, IsRegular.isIntegrallyClosed_stalk x⟩
  have : IsRegular N := IsRegular.of_isIntegrallyClosed_stalk
    (Scheme.relativeNormalization_normal_stalks j hstalk) hdN
  exact ⟨inferInstance, hs, hdN, smooth_of_isRegular _⟩

end Curve

end Langlands.AbelianScheme

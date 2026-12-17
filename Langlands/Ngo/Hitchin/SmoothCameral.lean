import Langlands.Ngo.Hitchin.SplitCameral
import Langlands.AlgebraicGeometry.SmoothStalkDomain
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian

/-! # Smooth cameral parameters and connected splitting covers -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

section Family

variable {B : Scheme.{u}} (X : Over B) {T C : Over X.left} (π : T ⟶ C)
  {A S : Over B} (a : Parameter X C A)

/-- The cameral family viewed over its parameter scheme. -/
abbrev cameralProjection : (cameralCover X π a).left ⟶ A.left :=
  (cameralCover X π a).hom ≫ projection X A

/-- Reindexing a parameter pulls back the cameral family over the parameter scheme. -/
theorem cameralProjection_isPullback (f : S ⟶ A) (b : Parameter X C S)
    (hf : (Over.pullback X.hom).map f ≫ a = b) :
    ∃ g, IsPullback g (cameralProjection X π b) (cameralProjection X π a) f.left := by
  have h := cameral_isPullback X π b
  have hb : ((Over.pullback X.hom).map f).left ≫ a.left = b.left :=
    congrArg CommaMorphism.left hf
  rw [← hb] at h
  exact ⟨_, (h.of_right' (cameral_isPullback X π a)).paste_vert (family_isPullback X f)⟩

variable [IsProper X.hom] [IsFinite π.left] [IsLocallyNoetherian A.left]

/-- The complement of the proper image of the non-smooth locus. -/
def smoothCameralOpen : A.left.Opens :=
  let p := cameralProjection X π a
  ⟨(p '' (p.smoothLocus : Set (cameralCover X π a).left)ᶜ)ᶜ,
    (p.isClosedMap _ p.smoothLocus.isOpen.isClosed_compl).isOpen_compl⟩

theorem mem_smoothCameralOpen (t : A.left) :
    t ∈ smoothCameralOpen X π a ↔ ∀ y, cameralProjection X π a y = t →
      y ∈ (cameralProjection X π a).smoothLocus := by
  let p := cameralProjection X π a
  change (¬ ∃ y, y ∉ p.smoothLocus ∧ p y = t) ↔ _
  exact ⟨fun h y hy => by_contra fun hn => h ⟨y, hn, hy⟩,
    fun h ⟨y, hn, hy⟩ => hn (h y hy)⟩

/-- Every test supported in the open has a smooth cameral family. -/
theorem smooth_cameralProjection_of_range (f : S ⟶ A) (b : Parameter X C S)
    (hf : (Over.pullback X.hom).map f ≫ a = b)
    (h : Set.range f.left ⊆ (smoothCameralOpen X π a : Set A.left)) :
    Smooth (cameralProjection X π b) := by
  obtain ⟨g, sq⟩ := cameralProjection_isPullback X π a f b hf
  let p := cameralProjection X π a
  have hsub : Set.range g ⊆ Set.range p.smoothLocus.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact (mem_smoothCameralOpen X π a _).mp (h ⟨cameralProjection X π b y, rfl⟩) _
      (congrArg (fun m => m y) sq.w)
  have hs : Smooth (p.smoothLocus.ι ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← p.smoothLocus.ι.preimage_smoothLocus_eq p,
      Scheme.Opens.ι_preimage_self]
  have r := (IsOpenImmersion.isPullback_lift_id _ _ hsub).paste_vert sq
  rw [Category.id_comp] at r
  exact MorphismProperty.of_isPullback r hs

end Family

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) {T C : Over X.left} (π : T ⟶ C)
  (a : Parameter X C (Over.mk (𝟙 (Spec (.of k)))))

/-- Criterion at the classifying point of a rational parameter. -/
theorem smooth_cameral_of_mem [IsProper X.hom] [IsFinite π.left]
    {A : Over (Spec (.of k))} [IsLocallyNoetherian A.left]
    (e : (schemeYoneda _).obj A ≅ base X C)
    (h : (classify X e a).left (IsLocalRing.closedPoint k) ∈
      smoothCameralOpen X π (evaluation X e)) :
    Smooth ((cameralCover X π a).hom ≫ (family X _).hom ≫ X.hom) := by
  have hs := smooth_cameralProjection_of_range X π (evaluation X e) (classify X e a) a
    (evaluation_classify X e a) (by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum k) y (IsLocalRing.closedPoint k)]
      exact h)
  change Smooth ((cameralCover X π a).hom ≫ pullback.snd (𝟙 _) X.hom ≫ X.hom)
  rw [← pullback.condition, Category.comp_id]
  exact hs

/-- The connectedness input in the smooth case of the splitting construction
suffices for irreducibility. -/
theorem irreducible_splitCameral_of_smooth (R : Over X.left) [Etale R.hom]
    (h : Smooth ((cameralCover X π a).hom ≫ (family X _).hom ≫ X.hom))
    [ConnectedSpace (splitCameralCover X R π a).left] :
    IrreducibleSpace (splitCameralCover X R π a).left := by
  let p := splitCameralFst X R π a ≫ (cameralCover X π a).hom ≫ (family X _).hom ≫ X.hom
  have : Smooth p := by
    unfold p
    infer_instance
  let : IsLocallyNoetherian (splitCameralCover X R π a).left :=
    LocallyOfFiniteType.isLocallyNoetherian p
  exact irreducibleSpace_of_isDomain_stalk _ fun x =>
    isDomain_stalk_of_mem_smoothLocus p (by rw [p.smoothLocus_eq_top]; exact trivial)

end Langlands.Ngo.Hitchin

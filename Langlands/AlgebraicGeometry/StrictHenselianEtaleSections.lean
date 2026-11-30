import Langlands.AbelianScheme.NeronModel
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified

/-! # Sections of étale schemes over a strictly Henselian local ring and geometric points -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry

/-- **Rigidity of field-valued points.** Two points `Spec K ⟶ X` with the same image point
and the same composite with `f` agree, provided the residue field map of `f` at that point is
surjective. -/
theorem eq_of_comp_eq_of_residueFieldMap_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    {K : Type u} [Field K] (g₁ g₂ : Spec (CommRingCat.of K) ⟶ X) (t : Spec (CommRingCat.of K))
    (hpt : g₁ t = g₂ t) (hf : g₁ ≫ f = g₂ ≫ f)
    (hs : Function.Surjective (f.residueFieldMap (g₂ t))) : g₁ = g₂ := by
  obtain ⟨⟨x₁, φ₁⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₁
  obtain ⟨⟨x₂, φ₂⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective g₂
  simp only [Scheme.SpecToEquivOfField_symm_apply] at hpt hf hs ⊢
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply,
    Scheme.fromSpecResidueField_apply] at hpt
  subst hpt
  have hx : ((Scheme.SpecToEquivOfField K X).symm ⟨x₁, φ₂⟩) t = x₁ := by
    rw [Scheme.SpecToEquivOfField_symm_apply, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  rw [hx] at hs
  have e : ∀ φ : X.residueField x₁ ⟶ CommRingCat.of K,
      (Spec.map φ ≫ X.fromSpecResidueField x₁) ≫ f =
        (Scheme.SpecToEquivOfField K Y).symm ⟨f x₁, f.residueFieldMap x₁ ≫ φ⟩ := by
    intro φ
    rw [Scheme.SpecToEquivOfField_symm_apply, Spec.map_comp, Category.assoc, Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  rw [e, e] at hf
  have hφ : f.residueFieldMap x₁ ≫ φ₁ = f.residueFieldMap x₁ ≫ φ₂ :=
    eq_of_heq (Sigma.mk.inj_iff.mp ((Scheme.SpecToEquivOfField K Y).symm.injective hf)).2
  have h12 : φ₁ = φ₂ := by
    ext a
    obtain ⟨b, rfl⟩ := hs a
    exact congrArg (fun h => h.hom b) hφ
  rw [h12]

/-- The geometric special point of a local ring lies over the closed point. -/
lemma geometricSpecialPoint_apply (R : Type u) [CommRing R] [IsLocalRing R]
    (t : Spec (CommRingCat.of (AlgebraicClosure (ResidueField R)))) :
    AbelianScheme.geometricSpecialPoint R t = closedPoint R := by
  have h1 : Spec.algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)) t =
      closedPoint (ResidueField R) := Subsingleton.elim (α := PrimeSpectrum (ResidueField R)) _ _
  have : IsLocalHom (CommRingCat.Hom.hom (CommRingCat.ofHom (algebraMap R (ResidueField R)))) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
  exact (Scheme.Hom.comp_apply _ _ t).trans ((congrArg _ h1).trans Spec_closedPoint)

/-- At a point over the closed point of a local ring with separably closed residue field, the
residue field map of an étale morphism is surjective. -/
lemma residueFieldMap_surjective_of_etale {R : Type u} [CommRing R] [IsLocalRing R]
    [IsSepClosed (ResidueField R)] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R))
    [Etale p] (z : X) (hz : p z = closedPoint R) :
    Function.Surjective (p.residueFieldMap z) := by
  have : IsSepClosed ((Spec (CommRingCat.of R)).residueField (closedPoint R)) :=
    GroupScheme.isSepClosed_residueField_closedPoint R
  have : IsSepClosed ((Spec (CommRingCat.of R)).residueField (p z)) :=
    FieldTheory.isSepClosed_of_ringEquiv
      ((Spec (CommRingCat.of R)).residueFieldCongr hz).symm.commRingCatIsoToRingEquiv
  let _ : Algebra ((Spec (CommRingCat.of R)).residueField (p z)) (X.residueField z) :=
    (p.residueFieldMap z).hom.toAlgebra
  exact IsSepClosed.algebraMap_surjective (k := (Spec (CommRingCat.of R)).residueField (p z))
    (K := X.residueField z)

/-- Sections of a formally unramified morphism of finite type over a local ring are
determined by their value at the geometric special point. -/
theorem eq_of_geometricSpecialPoint_comp_eq {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of R)) [FormallyUnramified p]
    [LocallyOfFiniteType p] (σ τ : Spec (CommRingCat.of R) ⟶ X) (hσ : σ ≫ p = 𝟙 _)
    (hτ : τ ≫ p = 𝟙 _)
    (h : AbelianScheme.geometricSpecialPoint R ≫ σ = AbelianScheme.geometricSpecialPoint R ≫ τ) :
    σ = τ := by
  let u : Spec (CommRingCat.of R) ⟶ pullback p p := pullback.lift σ τ (hσ.trans hτ.symm)
  have hgu : AbelianScheme.geometricSpecialPoint R ≫ u =
      (AbelianScheme.geometricSpecialPoint R ≫ σ) ≫ pullback.diagonal p := by
    apply pullback.hom_ext
    · simp [u]
    · simp [u, h]
  let t₀ : Spec (CommRingCat.of (AlgebraicClosure (ResidueField R))) := closedPoint _
  have hmem : u (closedPoint R) ∈ (pullback.diagonal p).opensRange := by
    rw [← geometricSpecialPoint_apply R t₀, ← Scheme.Hom.comp_apply, hgu,
      Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  have hpre := Scheme.preimage_eq_top_of_closedPoint_mem u hmem
  have hu : Set.range u ⊆ Set.range (pullback.diagonal p) := by
    rintro _ ⟨x, rfl⟩
    have : x ∈ u ⁻¹ᵁ (pullback.diagonal p).opensRange := hpre ▸ trivial
    exact this
  let l := IsOpenImmersion.lift (pullback.diagonal p) u hu
  have hl : l ≫ pullback.diagonal p = u := IsOpenImmersion.lift_fac _ _ _
  calc σ = u ≫ pullback.fst p p := (pullback.lift_fst _ _ _).symm
    _ = l := by rw [← hl, Category.assoc, pullback.diagonal_fst, Category.comp_id]
    _ = u ≫ pullback.snd p p := by
      rw [← hl, Category.assoc, pullback.diagonal_snd, Category.comp_id]
    _ = τ := pullback.lift_snd _ _ _

/-- Over a strictly Henselian local ring, every geometric point of an étale scheme over the
geometric special point is the value of a section. -/
theorem exists_section_of_geometricSpecialPoint {R : Type u} [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of R)) [Etale p]
    (y : Spec (CommRingCat.of (AlgebraicClosure (ResidueField R))) ⟶ X)
    (hy : y ≫ p = AbelianScheme.geometricSpecialPoint R) :
    ∃ σ : Spec (CommRingCat.of R) ⟶ X, σ ≫ p = 𝟙 _ ∧
      AbelianScheme.geometricSpecialPoint R ≫ σ = y := by
  let t₀ : Spec (CommRingCat.of (AlgebraicClosure (ResidueField R))) := closedPoint _
  let z := y t₀
  have hz : p z = closedPoint R := by
    rw [← geometricSpecialPoint_apply R t₀, ← hy, Scheme.Hom.comp_apply]
  have hs := residueFieldMap_surjective_of_etale p z hz
  let r := p.residueFieldMap z
  have : IsIso r := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨r.hom.injective, hs⟩
  let b : Spec ((Spec (CommRingCat.of R)).residueField (closedPoint R)) ⟶ X :=
    Spec.map (inv r ≫ ((Spec (CommRingCat.of R)).residueFieldCongr hz).hom) ≫
      X.fromSpecResidueField z
  have hb : b ≫ p = (Spec (CommRingCat.of R)).fromSpecResidueField (closedPoint R) := by
    simp only [b, Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [← Spec.map_comp_assoc]
    simp only [r, IsIso.hom_inv_id_assoc]
    exact Scheme.residueFieldCongr_fromSpecResidueField hz
  obtain ⟨σ, hσ, hσb⟩ := CommutativeAlgebra.HenselianSections.exists_section_of_smooth p b hb
  refine ⟨σ, hσ, ?_⟩
  apply eq_of_comp_eq_of_residueFieldMap_surjective p _ _ t₀ _ _ hs
  · let c : Spec ((Spec (CommRingCat.of R)).residueField (closedPoint R)) := closedPoint _
    have hc := Scheme.fromSpecResidueField_apply (X := Spec (CommRingCat.of R)) (closedPoint R) c
    rw [Scheme.Hom.comp_apply, geometricSpecialPoint_apply, ← hc, ← Scheme.Hom.comp_apply, hσb]
    simp only [b, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, z]
  · rw [Category.assoc, hσ, Category.comp_id, hy]

end Langlands.AlgebraicGeometry

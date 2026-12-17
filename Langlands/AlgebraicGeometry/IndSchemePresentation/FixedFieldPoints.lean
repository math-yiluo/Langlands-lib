import Langlands.AlgebraicGeometry.IndSchemePresentation.DomainConstancy

/-! # Constancy detected by endomorphisms of algebraically closed extensions -/

noncomputable section
set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}

/-- Every endomorphism of an algebraically closed extension acts trivially on points. -/
def FixedOnClosedFields (F : CommAlgCat.{u} K ⥤ Type v) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L] (σ : L →ₐ[K] L)
    (x : F.obj (CommAlgCat.of K L)), F.map (CommAlgCat.ofHom σ) x = x

/-- For a monic family over a field, endomorphism invariance forces the field
to be purely inseparable over the ground field. -/
theorem FixedOnClosedFields.purelyInseparable (h : FixedOnClosedFields F)
    (R : Type u) [Field R] [Algebra K R] {x : F.obj (CommAlgCat.of K R)}
    (hx : IsMonicFamily (k := CommRingCat.of K) (F := F) (A := CommAlgCat.of K R) x) :
    IsPurelyInseparable K R := by
  let L := AlgebraicClosure R
  let j : CommAlgCat.of K R ⟶ CommAlgCat.of K L :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom K R L)
  have aux (f : R →ₐ[K] L) : F.map (CommAlgCat.ofHom f) x = F.map j x := by
    obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := K) (L := R) (E := L) (M := L) f
    have hj : j ≫ CommAlgCat.ofHom σ = CommAlgCat.ofHom f := by
      ext a
      exact DFunLike.congr_fun hσ a
    rw [← hj, F.map_comp]
    exact h L σ (F.map j x)
  rw [isPurelyInseparable_iff_subsingleton_emb, subsingleton_iff]
  intro f g
  have he : CommAlgCat.ofHom f = CommAlgCat.ofHom g :=
    hx (CommAlgCat.of K L) ((aux f).trans (aux g).symm)
  exact congrArg CommAlgCat.Hom.hom he

variable (P : IndSchemePresentation (k := CommRingCat.of K) F)

private theorem residue_isIso [IsAlgClosed K] (h : FixedOnClosedFields F)
    (n : ℕ) (z : (P.X n).left) :
    IsIso ((P.X n).left.fromSpecResidueField z ≫ (P.X n).hom) := by
  let Y := P.X n
  let R := Y.left.residueField z
  let i := Y.left.fromSpecResidueField z
  let a : CommRingCat.of K ⟶ R := Spec.preimage (i ≫ Y.hom)
  have ha : Spec.map a = i ≫ Y.hom := Spec.map_preimage _
  let := a.hom.toAlgebra
  let t : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K R)) ⟶ P.X n :=
    Over.homMk i ha.symm
  have : Mono t := by
    have : Mono t.left := inferInstanceAs (Mono (Y.left.fromSpecResidueField z))
    exact Over.mono_of_mono_left _
  have := h.purelyInseparable R (P.isMonicFamily_points n t)
  have := IsPurelyInseparable.isAlgebraic K R
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := R))
  change IsIso (i ≫ Y.hom)
  rw [← ha]
  infer_instance

include P in
/-- Every point over an algebraically closed field extension is rational over
the base, without a finiteness assumption on the stages. -/
theorem FixedOnClosedFields.constantOnDomains [IsAlgClosed K]
    (h : FixedOnClosedFields F) : ConstantOnDomains F := by
  apply P.constantOnDomains_of_fields
  intro L _ _ _ x
  obtain ⟨n, t, rfl⟩ := P.exhaustive _ x
  let Y := P.X n
  obtain ⟨⟨z, a⟩, ha⟩ := (Scheme.SpecToEquivOfField L Y.left).symm.surjective t.left
  change Spec.map a ≫ Y.left.fromSpecResidueField z = t.left at ha
  let i := Y.left.fromSpecResidueField z
  have : IsIso (i ≫ Y.hom) := residue_isIso P h n z
  let b := inv (i ≫ Y.hom) ≫ i
  have hb : b ≫ Y.hom = 𝟙 _ := by
    unfold b
    rw [Category.assoc, IsIso.inv_hom_id]
  let s : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ P.X n :=
    Over.homMk b (hb.trans (by
      rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]))
  refine ⟨P.points n _ s, ?_⟩
  rw [P.natural]
  apply congrArg (P.points n _)
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L))).hom ≫ b = t.left
  rw [← Over.w t, ← ha]
  change ((Spec.map a ≫ i) ≫ Y.hom) ≫ inv (i ≫ Y.hom) ≫ i = Spec.map a ≫ i
  rw [Category.assoc (Spec.map a) i, Category.assoc, IsIso.hom_inv_id_assoc]

end Langlands.IndSchemePresentation

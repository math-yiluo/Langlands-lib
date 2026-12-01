import Langlands.GroupScheme.IntegralModel.BaseChangePoints
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelBaseChange

/-! # Reduction of extended sections on original model coordinates -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 130000

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology

private theorem coefficientSquare_fst_fst {S T U V : Scheme.{u}}
    (b : T ⟶ S) (c : V ⟶ T) (d : U ⟶ S) (e : V ⟶ U)
    (h : c ≫ b = e ≫ d) (H : GroupScheme S) :
    (((baseChangeCompIso b c H).symm ≪≫
      eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj H) h) ≪≫
      baseChangeCompIso d e H).hom).hom.hom.left ≫
        pullback.fst (pullback.snd H.X.hom d) e ≫ pullback.fst H.X.hom d =
      pullback.fst (pullback.snd H.X.hom b) c ≫ pullback.fst H.X.hom b := by
  let j := eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj H) h)
  have hj : j.hom.hom.hom.left ≫ pullback.fst H.X.hom (e ≫ d) =
      pullback.fst H.X.hom (c ≫ b) := by
    suffices ∀ {a a' : V ⟶ S} (ha : a = a'),
        (eqToIso (congrArg (fun f => (GroupScheme.baseChange f).obj H) ha)).hom.hom.hom.left ≫
          pullback.fst H.X.hom a' = pullback.fst H.X.hom a by exact this h
    intro a a' ha
    subst a'
    simp
  have hde : (baseChangeCompIso d e H).hom.hom.hom.left ≫
        pullback.fst (pullback.snd H.X.hom d) e ≫ pullback.fst H.X.hom d =
      pullback.fst H.X.hom (e ≫ d) := by
    rw [← baseChangeCompIso_inv_fst d e H, ← Category.assoc]
    have hi : (baseChangeCompIso d e H).hom.hom.hom.left ≫
        (baseChangeCompIso d e H).inv.hom.hom.left = 𝟙 _ :=
      congrArg (fun f => f.hom.hom.left) (baseChangeCompIso d e H).hom_inv_id
    rw [hi, Category.id_comp]
  change ((baseChangeCompIso b c H).inv.hom.hom.left ≫
      (j.hom.hom.hom.left ≫ (baseChangeCompIso d e H).hom.hom.hom.left)) ≫
        pullback.fst (pullback.snd H.X.hom d) e ≫ pullback.fst H.X.hom d = _
  simp only [Category.assoc]
  rw [hde, hj, baseChangeCompIso_inv_fst]

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    [IsLocalHom (algebraMap R A)]

local notation "k" => IsLocalRing.ResidueField R
local notation "κ" => IsLocalRing.ResidueField A

/-- The residue comparison preserves the projection to the original group
scheme through the two successive coefficient pullbacks. -/
theorem specialFibreBaseChangeIso_fst_fst :
    (M.specialFibreBaseChangeIso A L).hom.hom.hom.left ≫
        pullback.fst (M.baseChange A L).group.X.hom (residueBaseMap A) ≫
        pullback.fst M.group.X.hom (Spec.algebraMap R A) =
      pullback.fst M.specialFibre.X.hom (baseMap k κ) ≫
        pullback.fst M.group.X.hom (residueBaseMap R) := by
  exact coefficientSquare_fst_fst (residueBaseMap R) (baseMap k κ)
    (Spec.algebraMap R A) (residueBaseMap A) (residueCoefficientSquare (R := R) A) M.group

/-- Reduction of an extended section, regarded as a rational point of the
residue-field extension of the original special fibre. -/
def residueBaseChangePoint (s : (M.baseChange A L).integralSections) :
    rationalPoints (baseChanged k κ M.specialFibre) :=
  rationalPoints.map (M.specialFibreBaseChangeIso A L).inv ((M.baseChange A L).reduction s)

/-- Projection of the extended special-fibre point to the original model
is reduction of the original-model coefficient point. -/
theorem residueBaseChangePoint_fst (s : (M.baseChange A L).integralSections) :
    (baseChangeCoeffEquiv k κ M.specialFibre (M.residueBaseChangePoint A L s)).left ≫
        pullback.fst M.group.X.hom (residueBaseMap R) =
      residueBaseMap A ≫ (M.baseChangeSectionsEquiv A L s).left := by
  let N := M.baseChange A L
  let i := M.specialFibreBaseChangeIso A L
  have hi : i.inv.hom.hom.left ≫ i.hom.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) i.inv_hom_id
  have hs : (M.residueBaseChangePoint A L s).left ≫ i.hom.hom.hom.left =
      (N.reduction s).left := by
    change ((N.reduction s).left ≫ i.inv.hom.hom.left) ≫ i.hom.hom.hom.left = _
    rw [Category.assoc, hi, Category.comp_id]
  rw [baseChangeCoeffEquiv_left, baseChangeSectionsEquiv_left, Category.assoc,
    ← M.specialFibreBaseChangeIso_fst_fst A L, ← Category.assoc _ _ (_ ≫ _), hs]
  change (baseChangeSectionHom (residueBaseMap A) N.group s).left ≫
      pullback.fst N.group.X.hom (residueBaseMap A) ≫
        pullback.fst M.group.X.hom (Spec.algebraMap R A) =
    residueBaseMap A ≫ s.left ≫ pullback.fst M.group.X.hom (Spec.algebraMap R A)
  rw [← Category.assoc, baseChangeSectionHom_fst, Category.assoc]

/-- Act on an extended section by the coefficient automorphism of the
original model's points. -/
def coefficientConjugateSection (α : A ≃ₐ[R] A) (s : (M.baseChange A L).integralSections) :
    (M.baseChange A L).integralSections :=
  (M.baseChangeSectionsEquiv A L).symm ((M.baseChangeSectionsEquiv A L s).changeRing α.toAlgHom)

private theorem residueBaseMap_automorphism
    {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] (α : A ≃ₐ[R] A) :
    residueBaseMap A ≫ Spec.map (CommRingCat.ofHom α.toRingHom) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.ResidueField.mapAlgEquiv' α).toRingHom) ≫
        residueBaseMap A := by
  unfold residueBaseMap
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact (IsLocalRing.ResidueField.mapAlgEquiv'_residue α a).symm

private theorem point_ext_pullback {S T : Scheme.{u}} (b : T ⟶ S)
    (H : GroupScheme S) {X : Over T}
    {p q : X ⟶ ((GroupScheme.baseChange b).obj H).X}
    (h : p.left ≫ pullback.fst H.X.hom b = q.left ≫ pullback.fst H.X.hom b) : p = q := by
  apply Over.OverMorphism.ext
  exact pullback.hom_ext h ((Over.w p).trans (Over.w q).symm)

private theorem baseChangeCoeffEquiv_conjugate_left {k₀ k₁ : Type u} [Field k₀] [Field k₁]
    [Algebra k₀ k₁] (D : GroupScheme (Spec (CommRingCat.of k₀))) (β : k₁ ≃ₐ[k₀] k₁)
    (z : rationalPoints (baseChanged k₀ k₁ D)) :
    (baseChangeCoeffEquiv k₀ k₁ D (rationalConjugate k₀ k₁ D β z)).left =
      Spec.map (CommRingCat.ofHom β.toRingHom) ≫ (baseChangeCoeffEquiv k₀ k₁ D z).left := by
  rw [baseChangeCoeffEquiv_rationalConjugate]
  rfl

/-- Reduction of a conjugate section gives the conjugate of its reduced
point on the original special fibre's scalar extension. -/
theorem residueBaseChangePoint_coefficientConjugateSection
    (α : A ≃ₐ[R] A) (s : (M.baseChange A L).integralSections) :
    M.residueBaseChangePoint A L (M.coefficientConjugateSection A L α s) =
      rationalConjugate k κ M.specialFibre (IsLocalRing.ResidueField.mapAlgEquiv' α)
        (M.residueBaseChangePoint A L s) := by
  let β := IsLocalRing.ResidueField.mapAlgEquiv' α
  let B := Spec.map (CommRingCat.ofHom β.toRingHom)
  let C := Spec.map (CommRingCat.ofHom α.toRingHom)
  let j := pullback.fst M.group.X.hom (residueBaseMap R)
  let x := M.residueBaseChangePoint A L (M.coefficientConjugateSection A L α s)
  let z := M.residueBaseChangePoint A L s
  let y := rationalConjugate k κ M.specialFibre β z
  let E := baseChangeCoeffEquiv k κ M.specialFibre
  let s₀ := (M.baseChangeSectionsEquiv A L s).left
  let s₁ := (M.baseChangeSectionsEquiv A L (M.coefficientConjugateSection A L α s)).left
  have hα : s₁ = C ≫ s₀ := congrArg (fun v => v.left)
    ((M.baseChangeSectionsEquiv A L).apply_symm_apply
      ((M.baseChangeSectionsEquiv A L s).changeRing α.toAlgHom))
  have hβ : (E y).left = B ≫ (E z).left :=
    baseChangeCoeffEquiv_conjugate_left M.specialFibre β z
  have hp : (E x).left ≫ j = (E y).left ≫ j := calc
    (E x).left ≫ j = residueBaseMap A ≫ s₁ :=
      M.residueBaseChangePoint_fst A L (M.coefficientConjugateSection A L α s)
    _ = residueBaseMap A ≫ C ≫ s₀ := congrArg (residueBaseMap A ≫ ·) hα
    _ = B ≫ residueBaseMap A ≫ s₀ := by
      rw [← Category.assoc, show residueBaseMap A ≫ C = B ≫ residueBaseMap A from
        residueBaseMap_automorphism α, Category.assoc]
    _ = B ≫ (E z).left ≫ j := congrArg (B ≫ ·) (M.residueBaseChangePoint_fst A L s).symm
    _ = (E y).left ≫ j :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) hβ.symm)
  exact E.injective (point_ext_pullback (residueBaseMap R) M.group hp)

omit [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)] in
/-- The generic value of a coefficient-conjugate section is the prescribed
Galois conjugate when the integer and field automorphisms commute. -/
theorem integralPointMap_coefficientConjugateSection
    (α : A ≃ₐ[R] A) (σ : L ≃ₐ[K] L)
    (hσ : (algebraMap A L).comp α.toRingHom = σ.toRingHom.comp (algebraMap A L))
    (s : (M.baseChange A L).integralSections) :
    (M.baseChange A L).integralPointMap (M.coefficientConjugateSection A L α s) =
      rationalConjugate K L G σ ((M.baseChange A L).integralPointMap s) := by
  let N := M.baseChange A L
  apply (baseChangeCoeffEquiv K L G).injective
  rw [baseChangeCoeffEquiv_rationalConjugate]
  change N.coefficientPointMap K L (M.coefficientConjugateSection A L α s) =
    Lie.affineMap G σ.toAlgHom (N.coefficientPointMap K L s)
  apply (M.genericModelPointEquiv L).injective
  rw [genericModelPointEquiv_coefficientPointMap]
  apply Over.OverMorphism.ext
  rw [genericModelPointEquiv_left, Lie.affineMap_apply, Over.comp_left, Category.assoc]
  change _ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    ((N.coefficientPointMap K L s).left ≫ M.genericIso.inv.hom.hom.left) ≫
      pullback.fst M.group.X.hom (Spec.algebraMap R K)
  rw [← M.genericModelPointEquiv_left L (N.coefficientPointMap K L s),
    genericModelPointEquiv_coefficientPointMap]
  have hα : M.baseChangeSectionsEquiv A L (M.coefficientConjugateSection A L α s) =
      (M.baseChangeSectionsEquiv A L s).changeRing α.toAlgHom :=
    (M.baseChangeSectionsEquiv A L).apply_symm_apply _
  rw [hα]
  change Spec.algebraMap A L ≫ Spec.map (CommRingCat.ofHom α.toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap A L ≫ _
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hσ

end Langlands.GroupScheme.IntegralModel

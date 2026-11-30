import Langlands.Correspondence.Laumon.BoundaryInertiaRestriction

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

open Scheme ProEtale

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

private theorem map_op_triple {D E : Type*} [Category D] [Category E] (G : Dᵒᵖ ⥤ E)
    {V₀ V₁ V₂ V₃ : D} (a : V₀ ⟶ V₁) (b : V₁ ⟶ V₂) (c : V₂ ⟶ V₃) (d : V₀ ⟶ V₃)
    (h : a ≫ b ≫ c = d) :
    G.map d.op = G.map c.op ≫ G.map b.op ≫ G.map a.op := by
  rw [← h, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U] {W : C.Opens} [Nonempty W]
  (hW : IsAffineOpen W) {ℓ : ℕ} [Fact ℓ.Prime] (F : LisseSheaf ℓ U)
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]

local notation "Ω₀" => SeparableClosure C.functionField
local notation "η" => curveGenericPoint C U
set_option quotPrecheck false in
local notation "ηI" => boundaryInertiaPoint Q U

omit [Q.IsMaximal] in
private theorem mem_inertia_iff_exists_restrictScalars (σ : Gal(Ω₀/C.functionField)) :
    σ ∈ Q.inertia Gal(Ω₀/C.functionField) ↔
      ∃ σ' : Gal(Ω₀/placeInertiaField Q), σ'.restrictScalars C.functionField = σ := by
  have hfix : (placeInertiaField Q).fixingSubgroup = Q.inertia Gal(Ω₀/C.functionField) :=
    Ideal.fixingSubgroup_fixedField_inertia Q
  let e := (placeInertiaField Q).fixingSubgroupEquiv
  rw [← hfix]
  constructor
  · intro hσ
    exact ⟨e ⟨σ, hσ⟩, congrArg Subtype.val (e.symm_apply_apply ⟨σ, hσ⟩)⟩
  · rintro ⟨σ', rfl⟩
    exact (e.symm σ').property

/-- The sections over the separable closure viewed over the inertia field compute the
generic stalk. -/
private def boundaryInertiaStalkIso :
    F.obj.X.obj.obj (op (fieldExtObj Ω₀ ηI)) ≅
      (lisseStalk ℓ (fieldGeometricPoint C.functionField Ω₀)).obj (F.upperStar ℓ η) :=
  F.obj.X.obj.mapIso (fieldExtObjTowerIso (L := placeInertiaField Q) η).op ≪≫
    fieldPullbackStalkIso η F

omit [Q.IsMaximal] in
private theorem boundaryInertiaStalkIso_hom_naturality (σ : Gal(Ω₀/placeInertiaField Q)) :
    F.obj.X.obj.map (fieldExtAut ηI σ).op ≫ (boundaryInertiaStalkIso U F Q).hom =
      (boundaryInertiaStalkIso U F Q).hom ≫
        (resOver (WeilCoefficients.{u} ℓ)
          (fieldGaloisSpecIso (σ.restrictScalars C.functionField)).hom
          (fieldGaloisSpecIso_over (σ.restrictScalars C.functionField))).app
          (F.upperStar ℓ η).obj.X := by
  let e := F.obj.X.obj.map (fieldExtObjTowerIso (Ω := Ω₀) (L := placeInertiaField Q) η).hom.op
  let q := (fieldPullbackStalkIso (Ω := Ω₀) η F).hom
  let b := F.obj.X.obj.map (fieldExtAut η (σ.restrictScalars C.functionField)).op
  have he : F.obj.X.obj.map (fieldExtAut ηI σ).op ≫ e = e ≫ b :=
    map_op_square F.obj.X.obj (fieldExtObjTowerIso_hom_naturality η σ).symm
  have hq : b ≫ q = q ≫ _ :=
    fieldPullbackStalkIso_hom_naturality η F (σ.restrictScalars C.functionField)
  change _ ≫ (e ≫ q) = (e ≫ q) ≫ _
  rw [← Category.assoc, he, Category.assoc, hq, ← Category.assoc]

variable [WeaklyEtale (specInertiaInvariantsTo hW Q)] [IsDedekindDomain Γ(C, W)]
  (z : C) (hzW : z ∈ W) [(hW.primeIdealOf ⟨z, hzW⟩).asIdeal.IsMaximal]
  [Q.LiesOver (hW.primeIdealOf ⟨z, hzW⟩).asIdeal]

include hzW in
/-- Specialization embeds the direct-image stalk as the inertia invariants of the generic
monodromy. -/
theorem boundaryStalkRestriction_injective_and_range
    (hp0 : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal ≠ ⊥) :
    Function.Injective (boundaryStalkRestriction U hW F Q) ∧
      ∀ v, v ∈ LinearMap.range (boundaryStalkRestriction U hW F Q) ↔
        ∀ σ ∈ Q.inertia Gal(Ω₀/C.functionField),
          (genericMonodromy C U ℓ F).representation σ v = v := by
  let G := F.obj.X.obj
  let a := G.map (boundaryInertiaHom U hW Q).op
  let d := G.map (fieldExtHom Ω₀ ηI).op
  have ha : IsIso a := isIso_boundaryInertiaSectionsMap U hW F Q z hzW hp0
  let s := (boundaryClosedStalkIso U hW F Q).symm ≪≫ @asIso _ _ _ _ a ha
  let q := boundaryInertiaStalkIso U F Q
  let es := s.toLinearEquiv.toEquiv
  let eq := q.toLinearEquiv.toEquiv
  have hspec : boundarySpecialization U hW F Q = s.hom ≫ d ≫ q.hom := by
    let e := G.map (fieldExtObjTowerIso (Ω := Ω₀) (L := placeInertiaField Q) η).hom.op
    have hfac : boundarySectionRestriction U hW F Q = a ≫ d ≫ e :=
      map_op_triple G _ _ _ _ (boundaryGenericHom_factor U hW Q)
    let c := (boundaryClosedStalkIso U hW F Q).inv
    let t := (fieldPullbackStalkIso (Ω := Ω₀) η F).hom
    change c ≫ boundarySectionRestriction U hW F Q ≫ t = (c ≫ a) ≫ d ≫ (e ≫ t)
    calc
      _ = c ≫ (a ≫ d ≫ e) ≫ t := congrArg (fun f ↦ c ≫ f ≫ t) hfac
      _ = c ≫ a ≫ (d ≫ e) ≫ t := congrArg (c ≫ ·) (Category.assoc a (d ≫ e) t)
      _ = c ≫ a ≫ d ≫ e ≫ t := congrArg ((c ≫ a ≫ ·)) (Category.assoc d e t)
      _ = _ := (Category.assoc c a (d ≫ e ≫ t)).symm
  have hmap : (boundaryStalkRestriction U hW F Q : _ → _) = eq ∘ d ∘ es := by
    funext x
    exact congrArg (fun f ↦ f x) hspec
  have hact (σ : Gal(Ω₀/placeInertiaField Q)) (v : ToType (G.obj (op (fieldExtObj Ω₀ ηI)))) :
      (genericMonodromy C U ℓ F).representation (σ.restrictScalars C.functionField) (eq v) =
        eq (G.map (fieldExtAut ηI σ).op v) := by
    change fieldMonodromy ℓ C.functionField Ω₀ (F.upperStar ℓ η)
      (σ.restrictScalars C.functionField) (eq v) = _
    rw [fieldMonodromy_eq_resOver]
    exact congrArg (fun f ↦ f v) (boundaryInertiaStalkIso_hom_naturality U F Q σ).symm
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [hmap]
    exact eq.injective.comp ((F.property.injective_map_fieldExtHom ηI).comp es.injective)
  · change v ∈ Set.range (boundaryStalkRestriction U hW F Q : _ → _) ↔ _
    rw [hmap]
    constructor
    · rintro ⟨w, rfl⟩ σ hσ
      obtain ⟨σ', rfl⟩ := (mem_inertia_iff_exists_restrictScalars Q σ).1 hσ
      change (genericMonodromy C U ℓ F).representation (σ'.restrictScalars C.functionField)
        (eq (d (es w))) = eq (d (es w))
      rw [hact]
      exact congrArg eq (map_fieldExtAut_map_fieldExtHom (F := F.obj) ηI σ' (es w))
    · intro hv
      have hfixed (σ : Gal(Ω₀/placeInertiaField Q)) :
          G.map (fieldExtAut ηI σ).op (eq.symm v) = eq.symm v := by
        apply eq.injective
        rw [← hact, Equiv.apply_symm_apply]
        exact hv _ ((mem_inertia_iff_exists_restrictScalars Q _).2 ⟨σ, rfl⟩)
      obtain ⟨w, hw⟩ := F.property.exists_map_fieldExtHom_eq ηI (eq.symm v) hfixed
      refine ⟨es.symm w, ?_⟩
      change eq (d (es (es.symm w))) = v
      rw [Equiv.apply_symm_apply, show d w = eq.symm v from hw, Equiv.apply_symm_apply]

end Langlands.Henniart.Laumon

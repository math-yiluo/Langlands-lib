import Langlands.Ngo.Nonstandard.FieldTransport
import Langlands.Ngo.Nonstandard.ResidueSemisimple

/-! # Equivariant comparison along residue field isomorphisms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Langlands.AlgebraicGeometry

section Fields
variable {K L : Type u} [Field K] [Field L] (e : K ≃+* L)
local notation "Ω" => AlgebraicClosure

/-- Conjugate the absolute Galois action by the chosen prolongation of a field isomorphism. -/
def transportClosureAut : (Ω K ≃ₐ[K] Ω K) ≃* (Ω L ≃ₐ[L] Ω L) := by
  let E := IsAlgClosure.equivOfEquiv (Ω K) (Ω L) e
  have h (x : K) : E (algebraMap K (Ω K) x) = algebraMap L (Ω L) (e x) :=
    IsAlgClosure.equivOfEquiv_algebraMap _ _ e x
  have h' (x : L) : E.symm (algebraMap L (Ω L) x) = algebraMap K (Ω K) (e.symm x) :=
    IsAlgClosure.equivOfEquiv_symm_algebraMap _ _ e x
  refine {
    toFun := fun σ => { E.symm.trans (σ.toRingEquiv.trans E) with
      commutes' := fun x => show E (σ (E.symm (algebraMap L (Ω L) x))) = _ by
        rw [h', σ.commutes, h, e.apply_symm_apply] }
    invFun := fun τ => { E.trans (τ.toRingEquiv.trans E.symm) with
      commutes' := fun x => show E.symm (τ (E (algebraMap K (Ω K) x))) = _ by
        rw [h, τ.commutes, h', e.symm_apply_apply] }
    left_inv := ?_
    right_inv := ?_
    map_mul' := ?_ }
  · intro σ
    ext x
    change E.symm (E (σ (E.symm (E x)))) = σ x
    rw [E.symm_apply_apply, E.symm_apply_apply]
  · intro τ
    ext x
    change E (E.symm (τ (E (E.symm x)))) = τ x
    rw [E.apply_symm_apply, E.apply_symm_apply]
  · intro σ τ
    ext x
    change E (σ (τ (E.symm x))) = E (σ (E.symm (E (τ (E.symm x)))))
    rw [E.symm_apply_apply]

private lemma transportClosureAut_square (σ : Ω K ≃ₐ[K] Ω K) :
    let A := Scheme.Spec.mapIso (IsAlgClosure.equivOfEquiv (Ω K) (Ω L) e).toCommRingCatIso.op
    A.hom ≫ (specMapIso σ.toRingEquiv).hom =
      (specMapIso (transportClosureAut e σ).toRingEquiv).hom ≫ A.hom := by
  let E := IsAlgClosure.equivOfEquiv (Ω K) (Ω L) e
  change Spec.map E.toCommRingCatIso.hom ≫ Spec.map σ.toRingEquiv.toCommRingCatIso.hom =
    Spec.map (transportClosureAut e σ).toRingEquiv.toCommRingCatIso.hom ≫
      Spec.map E.toCommRingCatIso.hom
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change E (σ x) = E (σ (E.symm (E x)))
  rw [E.symm_apply_apply]

end Fields

variable {Y X : Scheme.{u}} (f : Y ⟶ X) (y : Y) [IsIso (f.residueFieldMap y)]

/-- A lift from the chosen geometric point of the source to that of the target. -/
def residuePointIso : Spec (.of (AlgebraicClosure (Y.residueField y))) ≅
    Spec (.of (AlgebraicClosure (X.residueField (f y)))) :=
  Scheme.Spec.mapIso (IsAlgClosure.equivOfEquiv _ _
    (asIso (f.residueFieldMap y)).commRingCatIsoToRingEquiv).toCommRingCatIso.op

lemma residuePointIso_over :
    (residuePointIso f y).hom ≫ geometricPoint X (f y) = geometricPoint Y y ≫ f := by
  let e := (asIso (f.residueFieldMap y)).commRingCatIsoToRingEquiv
  let E := IsAlgClosure.equivOfEquiv (AlgebraicClosure (X.residueField (f y)))
    (AlgebraicClosure (Y.residueField y)) e
  change Spec.map E.toCommRingCatIso.hom ≫ geometricPoint X (f y) = _
  unfold geometricPoint
  rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField y,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 2
  ext r
  exact IsAlgClosure.equivOfEquiv_algebraMap _ _ e r

/-- Galois isomorphism compatible with the chosen geometric lift. -/
def residueGaloisEquiv : ResidueGalois X (f y) ≃* ResidueGalois Y y :=
  transportClosureAut (asIso (f.residueFieldMap y)).commRingCatIsoToRingEquiv

lemma residuePointIso_square (σ : ResidueGalois X (f y)) :
    (residuePointIso f y).hom ≫ (specMapIso σ.toRingEquiv).hom =
      (specMapIso (residueGaloisEquiv f y σ).toRingEquiv).hom ≫ (residuePointIso f y).hom :=
  transportClosureAut_square (asIso (f.residueFieldMap y)).commRingCatIsoToRingEquiv σ

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

section Fibres
attribute [-instance] ModuleCat.instIsRightAdjointForgetLinearMapIdCarrier
  ModuleCat.isGrothendieckAbelian_of_commRing
  CategoryTheory.hasGlobalSectionsFunctor_of_hasLimitsOfShape

unseal CondensedQbarGeometricEvaluation.fiber

private def fieldIso (x : X) (ℓ : ℕ) [Fact ℓ.Prime] :
    CondensedQbarGeometricEvaluation.fiber ℓ X x ≅
      (geometricPoint X x)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
        fieldFiber (AlgebraicClosure (X.residueField x)) ℓ := Iso.refl _

private lemma residuePull_field (x : X) (σ : ResidueGalois X x) (N : Modules ℓ X) :
    residuePull x σ N = fieldPullAt (geometricPoint X x) _ (genericSpecMap_over x σ)
      (fieldIso x ℓ) N := rfl

private def compareEquiv {A B C D : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (i : A ≅ B) (j : C ≅ D) (e : B ≃ₗ[PadicAlgCl ℓ] D) : A ≃ₗ[PadicAlgCl ℓ] C :=
  i.toLinearEquiv.trans (e.trans j.symm.toLinearEquiv)

private lemma compare_operators {A B C D : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (i : A ≅ B) (j : C ≅ D) (e : B ≃ₗ[PadicAlgCl ℓ] D) (p : B → B) (q : D → D)
    (h : ∀ x, e (p x) = q (e x)) (z : A) :
    compareEquiv i j e (i.inv (p (i.hom z))) =
      j.inv (q (j.hom (compareEquiv i j e z))) := by
  change j.inv (e (i.hom (i.inv (p (i.hom z))))) = j.inv (q (j.hom (j.inv (e (i.hom z)))))
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply, h]

private def fieldBaseIso {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Y)
    (N : Modules ℓ X) :
    (fieldFiber K ℓ).obj ((b ≫ f)^*⟦Λ⟧.obj N) ≅
      (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj ((f)^*⟦Λ⟧.obj N)) :=
  (fieldFiber K ℓ).mapIso ((CondensedRing.upperStarComp Λ b f).app N)

private lemma fieldBaseIso_pull {K : Type u} [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ Y)
    (N : Modules ℓ X) (τ : Spec (.of K) ⟶ Spec (.of K)) (h : τ ≫ b = b)
    (ht : τ ≫ b ≫ f = b ≫ f) (w : (fieldFiber K ℓ).obj ((b ≫ f)^*⟦Λ⟧.obj N)) :
    (fieldBaseIso f b N).toLinearEquiv (fieldPull (b ≫ f) τ ht N w) =
      fieldPull b τ h ((f)^*⟦Λ⟧.obj N) ((fieldBaseIso f b N).toLinearEquiv w) :=
  fieldPull_base f N τ h ht w

private lemma compare_trans {V W Z : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (e : V ≃ₗ[PadicAlgCl ℓ] W) (i : W ≅ Z) (p : V → V) (q : W → W) (r : Z → Z)
    (h : ∀ v, e (p v) = q (e v)) (k : ∀ w, i.toLinearEquiv (q w) = r (i.toLinearEquiv w))
    (v : V) : (e.trans i.toLinearEquiv) (p v) = r ((e.trans i.toLinearEquiv) v) :=
  (congrArg i.toLinearEquiv (h v)).trans (k (e v))

section Comparison
variable {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {b : Spec (.of K) ⟶ X} (c : Spec (.of L) ⟶ Y)
    (a : Spec (.of L) ⟶ Spec (.of K)) [IsIso a] (h : a ≫ b = c ≫ f) (N : Modules ℓ X)

private def fieldComparison :
    (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N) ≃ₗ[PadicAlgCl ℓ]
    (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj ((f)^*⟦Λ⟧.obj N)) :=
  (fieldTransport a h N).trans (fieldBaseIso f c N).toLinearEquiv

private lemma fieldComparison_pull (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ b = b)
    (τ : Spec (.of L) ⟶ Spec (.of L)) (hτ : τ ≫ c = c) (sq : a ≫ σ = τ ≫ a)
    (v : (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N)) :
    fieldComparison f c a h N (fieldPull b σ hσ N v) =
      fieldPull c τ hτ ((f)^*⟦Λ⟧.obj N) (fieldComparison f c a h N v) := by
  have ht : τ ≫ c ≫ f = c ≫ f := by rw [← Category.assoc, hτ]
  exact compare_trans (fieldTransport a h N) (fieldBaseIso f c N) (fieldPull b σ hσ N)
    (fieldPull (c ≫ f) τ ht N) (fieldPull c τ hτ ((f)^*⟦Λ⟧.obj N))
    (fieldTransport_pull a h N σ hσ τ ht sq) (fieldBaseIso_pull f c N τ hτ ht) v

end Comparison

section Change
variable {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {b : Spec (.of K) ⟶ X} (c : Spec (.of L) ⟶ Y) (N : Modules ℓ X)
    {G : Modules ℓ X ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    {H : Modules ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}

private def changeAt (a : Spec (.of L) ⟶ Spec (.of K)) [IsIso a] (h : a ≫ b = c ≫ f)
    (i : G ≅ (b)^*⟦Λ⟧ ⋙ fieldFiber K ℓ) (j : H ≅ (c)^*⟦Λ⟧ ⋙ fieldFiber L ℓ) :
    G.obj N ≃ₗ[PadicAlgCl ℓ] H.obj ((f)^*⟦Λ⟧.obj N) :=
  compareEquiv (ℓ := ℓ) (A := G.obj N) (C := H.obj ((f)^*⟦Λ⟧.obj N))
    (B := (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N))
    (D := (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj ((f)^*⟦Λ⟧.obj N)))
    (i.app N) (j.app ((f)^*⟦Λ⟧.obj N)) (fieldComparison f c a h N)

private theorem changeAt_pull (a : Spec (.of L) ⟶ Spec (.of K)) [IsIso a] (h : a ≫ b = c ≫ f)
    (i : G ≅ (b)^*⟦Λ⟧ ⋙ fieldFiber K ℓ) (j : H ≅ (c)^*⟦Λ⟧ ⋙ fieldFiber L ℓ)
    (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ b = b)
    (τ : Spec (.of L) ⟶ Spec (.of L)) (hτ : τ ≫ c = c) (sq : a ≫ σ = τ ≫ a) (v : G.obj N) :
    changeAt f c N a h i j (fieldPullAt b σ hσ i N v) =
      fieldPullAt c τ hτ j ((f)^*⟦Λ⟧.obj N) (changeAt f c N a h i j v) := by
  exact compare_operators (ℓ := ℓ) (A := G.obj N) (C := H.obj ((f)^*⟦Λ⟧.obj N))
    (B := (fieldFiber K ℓ).obj ((b)^*⟦Λ⟧.obj N))
    (D := (fieldFiber L ℓ).obj ((c)^*⟦Λ⟧.obj ((f)^*⟦Λ⟧.obj N)))
    (i.app N) (j.app ((f)^*⟦Λ⟧.obj N)) (fieldComparison f c a h N)
    (fieldPull b σ hσ N) (fieldPull c τ hτ ((f)^*⟦Λ⟧.obj N))
    (fieldComparison_pull f c a h N σ hσ τ hτ sq) v

end Change

/-- Linear comparison of the chosen fibres before and after pullback. -/
def residueFiberTransport (N : Modules ℓ X) :
    (CondensedQbarGeometricEvaluation.fiber ℓ X (f y)).obj N ≃ₗ[PadicAlgCl ℓ]
      (CondensedQbarGeometricEvaluation.fiber ℓ Y y).obj ((f)^*⟦Λ⟧.obj N) :=
  changeAt f (geometricPoint Y y) N (residuePointIso f y).hom (residuePointIso_over f y)
    (fieldIso (f y) ℓ) (fieldIso y ℓ)

lemma residueFiberTransport_pull (N : Modules ℓ X) (σ : ResidueGalois X (f y))
    (z : (CondensedQbarGeometricEvaluation.fiber ℓ X (f y)).obj N) :
    residueFiberTransport f y N (residuePull (f y) σ N z) =
      residuePull y (residueGaloisEquiv f y σ) ((f)^*⟦Λ⟧.obj N) (residueFiberTransport f y N z) := by
  let τ := residueGaloisEquiv f y σ
  rw [residuePull_field, residuePull_field]
  exact changeAt_pull f (geometricPoint Y y) N (residuePointIso f y).hom (residuePointIso_over f y)
    (fieldIso (f y) ℓ) (fieldIso y ℓ) _ (genericSpecMap_over (f y) σ)
    _ (genericSpecMap_over y τ) (residuePointIso_square f y σ) z

end Fibres

variable [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]

private def equivOfApply {G H : Type u} [Group G] [Group H]
    {V W : ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (r : Representation (PadicAlgCl ℓ) G V) (s : Representation (PadicAlgCl ℓ) H W)
    (g : G ≃* H) (e : V ≃ₗ[PadicAlgCl ℓ] W)
    (p : G → V → V) (q : H → W → W) (hp : ∀ σ z, r σ z = p σ z)
    (hq : ∀ τ w, s τ w = q τ w) (h : ∀ σ z, e (p σ z) = q (g σ) (e z)) :
    Representation.Equiv r (s.comp g.toMonoidHom) :=
  Representation.Equiv.mk e (fun σ => LinearMap.ext fun z =>
    (congrArg e (hp σ z)).trans ((h σ z).trans (hq (g σ) (e z)).symm))

private def equivOfResiduePull (x : X) (N : Modules ℓ X) (P : Modules ℓ Y)
    (g : ResidueGalois X x ≃* ResidueGalois Y y)
    (e : (CondensedQbarGeometricEvaluation.fiber ℓ X x).obj N ≃ₗ[PadicAlgCl ℓ]
      (CondensedQbarGeometricEvaluation.fiber ℓ Y y).obj P)
    (h : ∀ σ z, e (residuePull x σ N z) = residuePull y (g σ) P (e z)) :
    Representation.Equiv (residueRepresentation x N)
      ((residueRepresentation y P).comp g.toMonoidHom) :=
  equivOfApply (residueRepresentation x N) (residueRepresentation y P) g e
    (fun σ => residuePull x σ N) (fun τ => residuePull y τ P)
    (residueRepresentation_apply x N) (residueRepresentation_apply y P) h

/-- The linear comparison on the stalks intertwines the Galois representations
with the change of group given by the same prolongation. -/
def residueTransport (N : Modules ℓ X) :
    Representation.Equiv (residueRepresentation (f y) N)
      ((residueRepresentation y ((f)^*⟦Λ⟧.obj N)).comp (residueGaloisEquiv f y).toMonoidHom) :=
  equivOfResiduePull y (f y) N ((f)^*⟦Λ⟧.obj N) (residueGaloisEquiv f y) (residueFiberTransport f y N)
    (residueFiberTransport_pull f y N)

/-- Pullback across a residue field isomorphism preserves and reflects semisimplicity. -/
theorem residueRepresentation_semisimple_pull_iff (N : Modules ℓ X) :
    Representation.IsSemisimpleRepresentation (residueRepresentation (f y) N) ↔
    Representation.IsSemisimpleRepresentation (residueRepresentation y ((f)^*⟦Λ⟧.obj N)) := by
  let r := residueRepresentation y ((f)^*⟦Λ⟧.obj N)
  let g := residueGaloisEquiv f y
  have hr : Set.range (r.comp g.toMonoidHom) = Set.range r := by
    ext v
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨g σ, rfl⟩
    · rintro ⟨τ, rfl⟩
      obtain ⟨σ, rfl⟩ := g.surjective τ
      exact ⟨σ, rfl⟩
  refine Iff.trans ?_ (Weil.FiniteIndexRestrictionSemisimplicity.isSemisimpleRepresentation_iff_of_range_eq
    (r.comp g.toMonoidHom) r hr)
  let e := residueTransport f y N
  exact ⟨fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h e,
    fun h => Langlands.Representation.isSemisimpleRepresentation_of_equiv h e.symm⟩

end Langlands.Ngo.Nonstandard

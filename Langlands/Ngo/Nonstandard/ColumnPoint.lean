import Langlands.Ngo.Nonstandard.ColumnResidue
import Langlands.Ngo.Nonstandard.CapPullResidue

/-! # Geometric point comparisons compatible with both germs and residue actions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Langlands.AlgebraicGeometry

section Fields

variable {K L : Type u} [Field K] [Field L] (f : K →+* L)
local notation "Ω" => AlgebraicClosure
variable (e : Ω K ≃+* Ω L)
    (he : ∀ x, e (algebraMap K (Ω K) x) = algebraMap L (Ω L) (f x))

/-- Restriction of the absolute Galois action along an embedding equipped
with an extension to an isomorphism of algebraic closures. -/
def restrictClosureAut (he : ∀ x, e (algebraMap K (Ω K) x) = algebraMap L (Ω L) (f x)) :
    (Ω L ≃ₐ[L] Ω L) →* (Ω K ≃ₐ[K] Ω K) where
  toFun τ := { e.trans (τ.toRingEquiv.trans e.symm) with
    commutes' := fun x => show e.symm (τ (e (algebraMap K (Ω K) x))) = _ by
      rw [he, τ.commutes, ← he, e.symm_apply_apply] }
  map_one' := by
    ext x
    exact e.symm_apply_apply x
  map_mul' := by
    intro σ τ
    ext x
    change e.symm (σ (τ (e x))) = e.symm (σ (e (e.symm (τ (e x)))))
    rw [e.apply_symm_apply]

lemma restrictClosureAut_square (τ : Ω L ≃ₐ[L] Ω L) :
    let A := Scheme.Spec.mapIso e.toCommRingCatIso.op
    A.hom ≫ (specMapIso (restrictClosureAut f e he τ).toRingEquiv).hom =
      (specMapIso τ.toRingEquiv).hom ≫ A.hom := by
  change Spec.map e.toCommRingCatIso.hom ≫
    Spec.map (restrictClosureAut f e he τ).toRingEquiv.toCommRingCatIso.hom =
      Spec.map τ.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map e.toCommRingCatIso.hom
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact e.apply_symm_apply (τ (e x))

end Fields

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    {x : X} {y : Y} (g : Y ⟶ X)

section Points

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

omit [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] in
private theorem field_change {K L : Type u} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {t : Spec (.of K) ⟶ X} (c : Spec (.of L) ⟶ Y)
    (a : Spec (.of L) ⟶ Spec (.of K)) [IsIso a] (ha : a ≫ t = c ≫ g)
    {G : Modules ℓ X ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    {H : Modules ℓ Y ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ)}
    (i : G ≅ (t)^*⟦Λ⟧ ⋙ fieldFiber K ℓ) (j : H ≅ (c)^*⟦Λ⟧ ⋙ fieldFiber L ℓ)
    (σ : Spec (.of K) ⟶ Spec (.of K)) (hσ : σ ≫ t = t)
    (τ : Spec (.of L) ⟶ Spec (.of L)) (hτ : τ ≫ c = c)
    (sq : a ≫ σ = τ ≫ a) (M : Modules ℓ X) (z : G.obj M) :
    let e := i ≪≫ fieldTransportIso a ha ℓ ≪≫ capSections.fieldBaseIso ℓ c g ≪≫
      Functor.isoWhiskerLeft (g)^*⟦Λ⟧ j.symm
    e.hom.app M (fieldPullAt t σ hσ i M z) =
      fieldPullAt c τ hτ j ((g)^*⟦Λ⟧.obj M) (e.hom.app M z) := by
  let u := i.app M
  let v := j.app ((g)^*⟦Λ⟧.obj M)
  let d := (capSections.fieldBaseIso ℓ c g).hom.app M
  let p := fieldPull t σ hσ M
  let q := fieldPull c τ hτ ((g)^*⟦Λ⟧.obj M)
  let r := fieldTransport a ha M
  change v.inv (d (r (u.hom (u.inv (p (u.hom z)))))) =
    v.inv (q (v.hom (v.inv (d (r (u.hom z))))))
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  have ht : τ ≫ c ≫ g = c ≫ g := by rw [← Category.assoc, hτ]
  have h₁ := fieldTransport_pull a ha M σ hσ τ ht sq (u.hom z)
  have h₂ := fieldPull_base (b := c) g M τ hτ ht (r (u.hom z))
  exact congrArg v.inv ((congrArg d h₁).trans h₂)

unseal CondensedQbarGeometricEvaluation.fiber

private def pointField (x : X) (ℓ : ℕ) [Fact ℓ.Prime] :
    fiber ℓ X x ≅ (geometricPoint X x)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙
      fieldFiber (AlgebraicClosure (X.residueField x)) ℓ := Iso.refl _

omit [TopologicalSpace.NoetherianSpace X] in
private lemma pointField_pull (x : X) (σ : ResidueGalois X x) (M : Modules ℓ X) :
    residuePull x σ M = fieldPullAt (geometricPoint X x) _ (genericSpecMap_over x σ)
      (pointField x ℓ) M := rfl

/-- A square of geometric automorphisms over a map of bases yields
intertwining for the same comparison that transports germs. -/
theorem capSections.pointIso_respects
    (a : Spec (.of (AlgebraicClosure (Y.residueField y))) ⟶
      Spec (.of (AlgebraicClosure (X.residueField x)))) [IsIso a]
    (ha : a ≫ geometricPoint X x = geometricPoint Y y ≫ g)
    (φ : ResidueGalois Y y →* ResidueGalois X x)
    (sq : ∀ τ, a ≫ (specMapIso (φ τ).toRingEquiv).hom = (specMapIso τ.toRingEquiv).hom ≫ a) :
    RespectsResidue g (pointIso g a ha ℓ) φ := by
  intro M τ z
  rw [residueRepresentation_apply, residueRepresentation_apply]
  rw [pointField_pull, pointField_pull]
  exact field_change g (geometricPoint Y y) a ha (pointField x ℓ) (pointField y ℓ)
    _ (genericSpecMap_over x (φ τ)) _ (genericSpecMap_over y τ) (sq τ) M z

end Points

/-- An algebraic residue extension admits a single comparison compatible
with pullback on sections and on Galois actions for every coefficient module. -/
theorem exists_residueComparison (ℓ : ℕ) [Fact ℓ.Prime] (hx : g y = x)
    (hy : (g.residueFieldMap y).hom.IsIntegral) :
    ∃ (θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y y)
      (φ : ResidueGalois Y y →* ResidueGalois X x),
      capSections.PullsGerms g θ ∧ RespectsResidue g θ φ := by
  subst x
  let K := X.residueField (g y)
  let L := Y.residueField y
  let f : K →+* L := (g.residueFieldMap y).hom
  let : Algebra K L := f.toAlgebra
  have : Algebra.IsIntegral K L := ⟨hy⟩
  let E := (IsAlgClosure.equivOfAlgebraic K L (AlgebraicClosure L) (AlgebraicClosure K)).symm
  let e := E.toRingEquiv
  have he (r : K) : e (algebraMap K (AlgebraicClosure K) r) =
      algebraMap L (AlgebraicClosure L) (f r) :=
    (E.commutes r).trans (IsScalarTower.algebraMap_apply K L (AlgebraicClosure L) r)
  let a := Scheme.Spec.mapIso e.toCommRingCatIso.op
  have ha : a.hom ≫ geometricPoint X (g y) = geometricPoint Y y ≫ g := by
    change Spec.map e.toCommRingCatIso.hom ≫ geometricPoint X (g y) = _
    unfold geometricPoint
    rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField y,
      ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
    ext r
    exact he r
  exact ⟨_, restrictClosureAut f e he, capSections.pointIso_pullsGerms g a.hom ha ℓ,
    capSections.pointIso_respects g a.hom ha _ (restrictClosureAut_square f e he)⟩

/-- The comparison for the restriction to an open can use the isomorphism
of residue fields induced by the immersion. -/
theorem exists_openComparison (ℓ : ℕ) [Fact ℓ.Prime] [IsOpenImmersion g] (hx : g y = x) :
    ∃ (θ : fiber ℓ X x ≅ (g)^*⟦Profinite.padicAlgClRingObj ℓ⟧ ⋙ fiber ℓ Y y)
      (φ : ResidueGalois Y y →* ResidueGalois X x), RespectsResidue g θ φ := by
  subst x
  have := g.isIso_residueFieldMap y
  let e := residueGaloisEquiv g y
  refine ⟨_, e.symm.toMonoidHom, capSections.pointIso_respects g (residuePointIso g y).hom
    (residuePointIso_over g y) _ ?_⟩
  intro τ
  have h := residuePointIso_square g y (e.symm τ)
  change _ = (specMapIso (e (e.symm τ)).toRingEquiv).hom ≫ _ at h
  rw [e.apply_symm_apply] at h
  exact h

end Langlands.Ngo.Nonstandard

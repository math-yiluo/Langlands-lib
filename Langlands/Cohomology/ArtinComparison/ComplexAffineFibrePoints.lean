import Langlands.Cohomology.ArtinComparison.ComplexSectionPoints
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Complex points of affine fibres and their characters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}
variable (q : Y ⟶ X) {U : X.left.Opens}

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

theorem exists_isAffineOpen_mem_complexZariskiOpen {x : complexPoints X}
    (hx : x ∈ complexZariskiOpen X U) :
    ∃ V : X.left.Opens, IsAffineOpen V ∧ x ∈ complexZariskiOpen X V ∧ V ≤ U := by
  let r : RationalPoint ℂ X := (rationalPointEquiv ℂ X).symm x
  change r.left (IsLocalRing.closedPoint ℂ) ∈ U at hx
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨V, hV, hxV, hVU⟩

theorem complexSectionAlgebra_app_commutes (c : ℂ) :
    letI := complexSectionAlgebra X U
    letI := complexSectionAlgebra Y (q.left ⁻¹ᵁ U)
    q.left.app U (algebraMap ℂ Γ(X.left, U) c) =
      algebraMap ℂ Γ(Y.left, q.left ⁻¹ᵁ U) c := by
  let e := (Scheme.ΓSpecIso (.of ℂ)).inv
  have hbase : q.left ≫ X.hom = Y.hom := Over.w q
  have appLE_congr (f g : Y.left ⟶ Spec (.of ℂ)) (hfg : f = g)
      (hf : q.left ⁻¹ᵁ U ≤ f ⁻¹ᵁ ⊤) (hg : q.left ⁻¹ᵁ U ≤ g ⁻¹ᵁ ⊤) :
      f.appLE ⊤ (q.left ⁻¹ᵁ U) hf = g.appLE ⊤ (q.left ⁻¹ᵁ U) hg := by
    subst g
    rfl
  have h : (e ≫ X.hom.appLE ⊤ U le_top) ≫ q.left.app U =
      e ≫ Y.hom.appLE ⊤ (q.left ⁻¹ᵁ U) le_top := by
    rw [Category.assoc, q.left.app_eq_appLE]
    exact congrArg (e ≫ ·) ((Scheme.Hom.appLE_comp_appLE q.left X.hom ⊤ U
      (q.left ⁻¹ᵁ U) le_top le_rfl).trans (appLE_congr _ _ hbase _ _))
  exact ConcreteCategory.congr_hom h c

private def pointInPreimage (x : complexZariskiOpen X U)
    (y : {y : complexPoints Y // complexMap q y = x.1}) :
    complexZariskiOpen Y (q.left ⁻¹ᵁ U) :=
  ⟨y.1, (complexZariskiOpen_mem_map q).mp (y.2.symm ▸ x.2)⟩

private def complexFibreEvaluate (x : complexZariskiOpen X U)
    (y : {y : complexPoints Y // complexMap q y = x.1}) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    Γ(Y.left, q.left ⁻¹ᵁ U) →ₐ[Γ(X.left, U)] ℂ := by
  letI := complexSectionAlgebra X U
  letI := (q.left.app U).hom.toAlgebra
  letI := (complexSectionEvaluate x).toRingHom.toAlgebra
  letI := complexSectionAlgebra Y (q.left ⁻¹ᵁ U)
  let y' := pointInPreimage q x y
  refine ⟨(complexSectionEvaluate y').toRingHom, fun a => ?_⟩
  change complexSectionEvaluate y' (q.left.app U a) = complexSectionEvaluate x a
  rw [complexSectionEvaluate_apply, complexSectionEvaluate_apply, ← complexLocalValue_map]
  exact congrArg (complexLocalValue X U a) y.2

private theorem complexFibreEvaluate_bijective [IsAffineHom q.left]
    (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    Function.Bijective (complexFibreEvaluate q x) := by
  let := complexSectionAlgebra X U
  let := (q.left.app U).hom.toAlgebra
  let := (complexSectionEvaluate x).toRingHom.toAlgebra
  let := complexSectionAlgebra Y (q.left ⁻¹ᵁ U)
  have hV : IsAffineOpen (q.left ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage _ hU
  constructor
  · intro y z h
    apply Subtype.ext
    have he : complexSectionEvaluate (pointInPreimage q x y) =
        complexSectionEvaluate (pointInPreimage q x z) :=
      AlgHom.ext fun b => AlgHom.congr_fun h b
    exact congrArg (fun w : complexZariskiOpen Y (q.left ⁻¹ᵁ U) => w.1)
      ((complexSectionEvaluate_bijective hV).injective he)
  · intro f
    let c : Γ(Y.left, q.left ⁻¹ᵁ U) →ₐ[ℂ] ℂ :=
      ⟨f.toRingHom, fun k => by
        change f (algebraMap ℂ Γ(Y.left, q.left ⁻¹ᵁ U) k) = k
        rw [← complexSectionAlgebra_app_commutes q (U := U) k]
        exact (f.commutes (algebraMap ℂ Γ(X.left, U) k)).trans ((complexSectionEvaluate x).commutes k)⟩
    obtain ⟨y, hy⟩ := (complexSectionEvaluate_bijective hV).surjective c
    let z : complexZariskiOpen X U := ⟨complexMap q y.1, (complexZariskiOpen_mem_map q).mpr y.2⟩
    have hz : complexSectionEvaluate z = complexSectionEvaluate x := by
      ext a
      rw [complexSectionEvaluate_apply, complexLocalValue_map, ← complexSectionEvaluate_apply y]
      exact (AlgHom.congr_fun hy (q.left.app U a)).trans (f.commutes a)
    have hzx : complexMap q y.1 = x.1 :=
      congrArg Subtype.val ((complexSectionEvaluate_bijective hU).injective hz)
    exact ⟨⟨y.1, hzx⟩, AlgHom.ext fun b => AlgHom.congr_fun hy b⟩

/-- Characters of the algebraic fibre at a complex point are points of the total
scheme over that point. -/
def complexAffineFibreCharacterEquiv [IsAffineHom q.left]
    (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    {y : complexPoints Y // complexMap q y = x.1} ≃
      (ℂ ⊗[Γ(X.left, U)] Γ(Y.left, q.left ⁻¹ᵁ U) →ₐ[ℂ] ℂ) := by
  letI := complexSectionAlgebra X U
  letI := (q.left.app U).hom.toAlgebra
  letI := (complexSectionEvaluate x).toRingHom.toAlgebra
  exact (Equiv.ofBijective _ (complexFibreEvaluate_bijective q hU x)).trans
    (AlgHom.liftEquiv Γ(X.left, U) ℂ Γ(Y.left, q.left ⁻¹ᵁ U) ℂ)

theorem complexAffineFibreCharacterEquiv_apply [IsAffineHom q.left]
    (hU : IsAffineOpen U) (x : complexZariskiOpen X U)
    (y : {y : complexPoints Y // complexMap q y = x.1})
    (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    complexAffineFibreCharacterEquiv q hU x y (1 ⊗ₜ[Γ(X.left, U)] b) =
      complexLocalValue Y (q.left ⁻¹ᵁ U) b y.1 := by
  let := complexSectionAlgebra X U
  let := (q.left.app U).hom.toAlgebra
  let := (complexSectionEvaluate x).toRingHom.toAlgebra
  change AlgHom.liftEquiv Γ(X.left, U) ℂ Γ(Y.left, q.left ⁻¹ᵁ U) ℂ
    (complexFibreEvaluate q x y) (1 ⊗ₜ[Γ(X.left, U)] b) = _
  simp only [AlgHom.liftEquiv_tmul, one_smul]
  exact complexSectionEvaluate_apply (pointInPreimage q x y) b

end Langlands.Cohomology.ArtinComparison

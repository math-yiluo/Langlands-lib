import Langlands.Stabilization.Elliptic.AdelicTorusDuality
import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.GroupScheme.TensorGaloisPoint

/-! # Descent of points from the geometric adeles -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open GroupScheme Global
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

section Tensor

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra k A]

/-- An element of `A` whose image `1 ⊗ a` lies in `K ⊗ 1` is a scalar. -/
theorem mem_range_algebraMap_of_tmul_eq (a : A) (b : K)
    (h : (1 : K) ⊗ₜ[k] a = b ⊗ₜ[k] (1 : A)) : a ∈ Set.range (algebraMap k A) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k K, φ 1 ≠ 0 := by
    by_contra hne
    push Not at hne
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff k (1 : K)).mp hne)
  let ψ : Module.Dual k K := (φ 1)⁻¹ • φ
  have hψ : ψ 1 = 1 := by
    change (φ 1)⁻¹ • φ 1 = 1
    rw [smul_eq_mul, inv_mul_cancel₀ hφ]
  let Φ : K ⊗[k] A →ₗ[k] A :=
    (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map ψ LinearMap.id
  have h1 : Φ ((1 : K) ⊗ₜ[k] a) = a := by
    simp [Φ, hψ]
  have h2 : Φ (b ⊗ₜ[k] (1 : A)) = algebraMap k A (ψ b) := by
    simp [Φ, Algebra.algebraMap_eq_smul_one]
  exact ⟨ψ b, by rw [← h2, ← h, h1]⟩

end Tensor

section Points

variable {k : Type u} [Field k] (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]

/-- A point over `A` whose image over `K ⊗ A` comes from a point over `K` is defined over the
base field, provided `k → A` is injective. -/
theorem exists_affineMap_ofId_eq_of_includeRight {K A : Type u} [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] (hA : Function.Injective (algebraMap k A))
    (x : Lie.AffinePoints G A) (y : Lie.AffinePoints G K)
    (h : Lie.affineMap G (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) x =
      Lie.affineMap G (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] A) y) :
    ∃ z : Lie.AffinePoints G k, Lie.affineMap G (Algebra.ofId k A) z = x := by
  refine CocharacterDatum.exists_affineMap_eq (Algebra.ofId k A) hA x (fun c => ?_)
  have hc := congrArg (fun p => (CocharacterDatum.coord p).hom c) h
  simp only [CocharacterDatum.coord_affineMap, CommAlgCat.hom_comp, CommAlgCat.hom_ofHom,
    AlgHom.comp_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.includeLeft_apply] at hc
  obtain ⟨e, he⟩ := mem_range_algebraMap_of_tmul_eq _ _ hc
  exact ⟨e, he⟩

end Points

section Sections

/-- Every point over the base field is the pullback of a rational section. -/
theorem exists_extendSection_eq_affineMap (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (A : Type u) [CommRing A] [Algebra F A]
    (z : Lie.AffinePoints G F) :
    ∃ s : SectionPoints F G, extendSection F G A s = Lie.affineMap G (Algebra.ofId F A) z := by
  let X := (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) F))
  have hX' : X.hom = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id F)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
    rfl
  have hX : IsIso X.hom := by
    rw [hX']
    infer_instance
  let t : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ X := Over.homMk (inv X.hom) (by simp)
  refine ⟨t ≫ z, ?_⟩
  change toUnit _ ≫ t ≫ z = (algSpec _).map (CommAlgCat.ofHom (Algebra.ofId F A)).op ≫ z
  rw [← Category.assoc]
  congr 1
  ext1
  rw [← cancel_mono X.hom, Over.w, Over.w]

/-- An adelic point whose image over the geometric adeles is diagonal comes from a rational
section, for an affine group scheme. -/
theorem exists_extendSection_of_extend_mem_range (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (x : AdelicGroupPoints F G)
    (hx : TensorGaloisPoint.extend F (AlgebraicClosure F) (Adeles F) G x ∈
      (geometricDiagonal F G).range) :
    ∃ s : SectionPoints F G, extendSection F G (Adeles F) s = x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨z, hz⟩ := exists_affineMap_ofId_eq_of_includeRight G
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F) x y hy.symm
  obtain ⟨s, hs⟩ := exists_extendSection_eq_affineMap F G (Adeles F) z
  exact ⟨s, hs.trans hz⟩

end Sections

end Langlands.Stabilization.Elliptic

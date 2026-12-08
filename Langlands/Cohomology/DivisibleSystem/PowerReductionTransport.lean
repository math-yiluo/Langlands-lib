import Langlands.Cohomology.DivisibleSystem.PowerReductionRefinement
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Associated
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Transport of scalar-power cokernel systems -/

noncomputable section

namespace Langlands.Cohomology.PowerReductionRefinement

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable {a : R} {L M : ℕᵒᵖ ⥤ C} {r : ℕ → ℕ}

/-- The power-cokernel property is invariant under isomorphism of systems. -/
theorem IsPowerCokernelSystem.ofIso (e : L ≅ M) (hM : IsPowerCokernelSystem a M r) :
    IsPowerCokernelSystem a L r := by
  intro n m h
  let f : (op m : ℕᵒᵖ) ⟶ op n := (homOfLE h).op
  let s := a ^ r n
  obtain ⟨w, ⟨hc⟩⟩ := hM n m h
  have hn := e.hom.naturality f
  change L.map f ≫ (e.app (op n)).hom = (e.app (op m)).hom ≫ M.map f at hn
  have hscalar : (s • 𝟙 (L.obj (op m))) ≫ (e.app (op m)).hom =
      (e.app (op m)).hom ≫ (s • 𝟙 (M.obj (op m))) := by
    simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
  have hw : (s • 𝟙 (L.obj (op m))) ≫ L.map f = 0 := by
    apply (cancel_mono (e.app (op n)).hom).mp
    rw [Category.assoc, hn, ← Category.assoc, hscalar, Category.assoc, w, comp_zero, zero_comp]
  have hc' := CokernelCofork.isColimitOfIsColimitOfIff hc (s • 𝟙 (L.obj (op m)))
    (e.app (op m)) (by
      intro W φ
      rw [← Category.assoc, hscalar, Category.assoc]
      exact ⟨fun hφ => by rw [hφ, comp_zero], fun hφ => (cancel_epi (e.app (op m)).hom).mp
        (hφ.trans comp_zero.symm)⟩)
  refine ⟨hw, ⟨IsColimit.ofIsoColimit hc' (Cofork.ext (e.app (op n)).symm ?_)⟩⟩
  change ((e.app (op m)).hom ≫ M.map f) ≫ (e.app (op n)).inv = L.map f
  rw [← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A functor preserving cokernels and the scalar powers carries the
power-cokernel property to the image system. -/
theorem IsPowerCokernelSystem.map {S : Type w'} [CommRing S]
    {D : Type u'} [Category.{v'} D] [Abelian D] [Linear S D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair F]
    {b : S} (hF : ∀ (k : ℕ) (X : C), F.map (a ^ k • 𝟙 X) = b ^ k • 𝟙 (F.obj X))
    (hL : IsPowerCokernelSystem a L r) :
    IsPowerCokernelSystem b (L ⋙ F) r := by
  intro n m h
  obtain ⟨w, ⟨hc⟩⟩ := hL n m h
  let c := isColimitCoforkMapOfIsColimit' F w hc
  let c' := CokernelCofork.isColimitOfIsColimitOfIff' c (b ^ r n • 𝟙 (F.obj (L.obj (op m))))
    (by intro W φ; rw [hF])
  exact ⟨_, ⟨c'⟩⟩

/-- If the original scalar is associated to the `e`th power of a parameter,
the original transitions are cokernels of that parameter to powers `e*n`. -/
theorem IsPowerCokernelSystem.of_associated_pow {b : R} {e : ℕ} (h : Associated b (a ^ e))
    (hL : IsPowerCokernelSystem b L id) :
    IsPowerCokernelSystem a L (e * ·) := by
  intro n m hnm
  obtain ⟨w, ⟨hc⟩⟩ := hL n m hnm
  obtain ⟨t, ht⟩ := h.pow_pow (n := n)
  have hzero {Q : C} (f : L.obj (op m) ⟶ Q) :
      (b ^ n • 𝟙 (L.obj (op m))) ≫ f = 0 ↔
        (a ^ (e * n) • 𝟙 (L.obj (op m))) ≫ f = 0 := by
    simp only [Linear.smul_comp, Category.id_comp]
    rw [pow_mul, ← ht, mul_comm (b ^ n) (t : R), mul_smul]
    exact t.isUnit.smul_eq_zero.symm
  exact ⟨_, ⟨CokernelCofork.isColimitOfIsColimitOfIff' hc
    (a ^ (e * n) • 𝟙 (L.obj (op m))) (by intro W φ; exact hzero φ)⟩⟩

end Langlands.Cohomology.PowerReductionRefinement

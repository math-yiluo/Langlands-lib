import Langlands.Ngo.Hitchin.SmoothCurveFormalDisc
import Langlands.AlgebraicGeometry.SmoothThickeningLiftingProof
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.DualNumber

/-! # First jets in an étale chart of a smooth curve -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

/-- The affine test given by the dual numbers has length two over the field. -/
theorem finrank_dualNumber (k : Type u) [Field k] : Module.finrank k (DualNumber k) = 2 := by
  let e : DualNumber k ≃ₗ[k] k × k :=
    { (TrivSqZeroExt.fstHom k k k).toLinearMap.prod (TrivSqZeroExt.sndHom k k) with
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Finiteness of the module used in restriction to a first jet. -/
theorem finite_dualNumber (k : Type u) [Field k] : Module.Finite k (DualNumber k) :=
  Module.finite_of_finrank_pos (by rw [finrank_dualNumber]; decide)

variable {k : Type u} [Field k]

open PowerSeries in
private theorem exists_dualNumber_truncation (k : Type u) [Field k] :
    ∃ f : PowerSeries k →+* DualNumber k, Function.Surjective f ∧
      (TrivSqZeroExt.fstHom k k k).toRingHom.comp f = constantCoeff ∧
      f.comp C = algebraMap k (DualNumber k) ∧ f (X ^ 2) = 0 := by
  let f : PowerSeries k →+* DualNumber k :=
    { toFun := fun s => ⟨constantCoeff s, coeff 1 s⟩
      map_zero' := by apply TrivSqZeroExt.ext <;> simp
      map_one' := by apply TrivSqZeroExt.ext <;> simp [coeff_one]
      map_add' := fun x y => TrivSqZeroExt.ext (map_add constantCoeff x y) (map_add (coeff 1) x y)
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · exact map_mul constantCoeff x y
        · change coeff 1 (x * y) = constantCoeff x * coeff 1 y + coeff 1 x * constantCoeff y
          rw [coeff_one_mul]
          ring }
  have h₁ (s : PowerSeries k) : (f s).fst = constantCoeff s := rfl
  have h₂ (s : PowerSeries k) : (f s).snd = coeff 1 s := rfl
  refine ⟨f, ?_, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · intro a
    refine ⟨C a.fst + X * C a.snd, ?_⟩
    apply TrivSqZeroExt.ext <;> simp [h₁, h₂]
  · apply RingHom.ext
    intro a
    apply TrivSqZeroExt.ext <;> simp [h₁, h₂, TrivSqZeroExt.algebraMap_eq_inl]
  · apply TrivSqZeroExt.ext <;> simp [h₁, h₂, pow_two]

private theorem exists_dualNumber_closedPoint {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 p] (x : Spec (.of k) ⟶ X) (hx : x ≫ p = 𝟙 _) :
    ∃ j : Spec (.of (DualNumber k)) ⟶ X,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ j = x ∧
      j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ∧
      IsClosedImmersion j := by
  have : SmoothOfRelativeDimension 1 (Over.mk p).hom := inferInstanceAs (SmoothOfRelativeDimension 1 p)
  obtain ⟨δ, hδ⟩ := smoothCurveFormalDisc k (Over.mk p) k (𝟙 _) x hx
  obtain ⟨f, hf, h₀, hC, hX⟩ := exists_dualNumber_truncation k
  refine ⟨Spec.map (CommRingCat.ofHom f) ≫ δ.toCurve, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h₀]
    exact hδ
  · have hv : δ.toCurve ≫ p = Spec.map (CommRingCat.ofHom PowerSeries.C) := by
      change (δ.map ≫ pullback.snd (𝟙 _) p) ≫ p = _
      rw [Category.assoc, ← pullback.condition, Category.comp_id]
      exact δ.over
    rw [Category.assoc, hv, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hC]
  · let I := Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}
    let m := Ideal.Quotient.mk I
    have hI : I ≤ RingHom.ker f :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hX))
    let r := Ideal.Quotient.lift I f (fun _ ha => hI ha)
    have hr : Function.Surjective r := fun a => by
      obtain ⟨b, rfl⟩ := hf a
      exact ⟨m b, rfl⟩
    have he : f = r.comp m := RingHom.ext fun _ => rfl
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom r)) :=
      IsClosedImmersion.spec_of_surjective _ hr
    have : IsClosedImmersion (Spec.map (CommRingCat.ofHom m) ≫ δ.map) := δ.isClosedImmersion 2
    have : IsIso (family (Over.mk p) (Over.mk (𝟙 _))).hom :=
      inferInstanceAs (IsIso (pullback.snd (𝟙 _) p))
    rw [he, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, FormalDisc.toCurve,
      ← Category.assoc (Spec.map (CommRingCat.ofHom m))]
    infer_instance

/-- Lift a rational point on a chart to a first jet which is a closed immersion
on the curve. Smoothness of the chart suffices for this lifting. -/
theorem exists_dualNumber_jet {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 p] {U : Scheme.{u}} (g : U ⟶ X) [Smooth g]
    (x : Spec (.of k) ⟶ U) (hx : x ≫ g ≫ p = 𝟙 _) :
    ∃ j : Spec (.of (DualNumber k)) ⟶ U,
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ j = x ∧
      j ≫ g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ∧
      IsClosedImmersion (j ≫ g) := by
  obtain ⟨d, hd, hdp, hdc⟩ := exists_dualNumber_closedPoint p (x ≫ g) (by rwa [Category.assoc])
  obtain ⟨j, hj, hjg⟩ := exists_lift_of_pow_eq_bot g 1
    (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) TrivSqZeroExt.fst_surjective
    (TrivSqZeroExt.kerIdeal_sq k k) x d hd.symm
  exact ⟨j, hj, by rwa [← Category.assoc, hjg], hjg.symm ▸ hdc⟩

end Langlands.Ngo.Hitchin

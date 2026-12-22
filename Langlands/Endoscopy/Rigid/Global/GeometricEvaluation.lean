import Langlands.Endoscopy.Rigid.Global.AdelicBand
import Langlands.Endoscopy.Rigid.Global.ShapiroInterpolation

/-! # Evaluation of geometric adeles at all conjugates of a place

The local coordinates used in the Shapiro construction of Kaletha,
*Global rigid inner forms*, §3.5, detect equality of tensors.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.GeometricAdeles

open Galois Langlands.Global Module
open scoped TensorProduct

universe u

variable {F : Type u} [Field F] [NumberField F]

/-- Projection onto the completion, including the archimedean places. -/
def atPlace : (v : Place F) → Adeles F →ₐ[F] Completion v
  | .inl w => { infiniteProjection F w with commutes' := infiniteProjection_diagonal F w }
  | .inr w => { finiteProjection F w with commutes' := finiteProjection_diagonal F w }

theorem adeles_ext {x y : Adeles F} (h : ∀ v : Place F, atPlace v x = atPlace v y) : x = y :=
  Prod.ext (funext fun w => h (.inl w)) (Subtype.ext (funext fun w => h (.inr w)))

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (v : Place F)

/-- Evaluate the left tensor factor through `ι` after applying `t`. -/
def evaluate (t : Gal(AlgebraicClosure F/F)) :
    GeometricAdeles F →ₐ[F] AlgebraicClosure (Completion v) :=
  Algebra.TensorProduct.lift ((embedding ι v).comp t.toAlgHom)
    ((IsScalarTower.toAlgHom F (Completion v) _).comp (atPlace v)) (fun _ _ => mul_comm _ _)

theorem evaluate_tmul (t : Gal(AlgebraicClosure F/F)) (a : AlgebraicClosure F) (c : Adeles F) :
    evaluate ι v t (a ⊗ₜ[F] c) = embedding ι v (t a) * algebraMap _ _ (atPlace v c) := rfl

theorem evaluate_act (t σ : Gal(AlgebraicClosure F/F)) (x : GeometricAdeles F) :
    evaluate ι v t (act σ x) = evaluate ι v (t * σ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem evaluate_decomp (d : Gal(AlgebraicClosure (Completion v)/Completion v))
    (t : Gal(AlgebraicClosure F/F)) (x : GeometricAdeles F) :
    evaluate ι v (decomp ι v d * t) x = d (evaluate ι v t x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    rw [evaluate_tmul, evaluate_tmul, AlgEquiv.mul_apply, decomp,
      decompositionHom_apply (embedding ι v) d, map_mul, d.commutes]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- A basis with the same finite indexing set as the conjugates. -/
def conjugateBasis (E : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    [Fintype Gal(E/F)] : Basis Gal(E/F) F E :=
  (finBasis F E).reindex (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]))

/-- Every tensor admits an adelic coefficient expansion over any sufficiently
large finite Galois extension. -/
theorem exists_expansion (x : GeometricAdeles F) :
    ∃ E₀ : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      ∀ E ≥ E₀, ∀ [Fintype Gal(E/F)] (b : Basis Gal(E/F) F E),
        ∃ c : Gal(E/F) → Adeles F, x = ∑ i, (b i : AlgebraicClosure F) ⊗ₜ[F] c i := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    refine ⟨FiniteGaloisIntermediateField.adjoin F {a}, fun E hE _ b => ?_⟩
    let z : E := ⟨a, FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp hE⟩
    refine ⟨fun i => b.repr z i • y, ?_⟩
    have h : ∑ i, b.repr z i • (b i : AlgebraicClosure F) = a := by
      have e := congrArg E.toIntermediateField.val.toLinearMap (b.sum_repr z)
      simp only [map_sum, map_smul] at e
      exact e
    rw [← h, TensorProduct.sum_tmul]
    simp only [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨Ex, hx⟩ := hx
    obtain ⟨Ey, hy⟩ := hy
    refine ⟨Ex ⊔ Ey, fun E hE _ b => ?_⟩
    obtain ⟨c, hc⟩ := hx E (le_sup_left.trans hE) b
    obtain ⟨d, hd⟩ := hy E (le_sup_right.trans hE) b
    exact ⟨fun i => c i + d i, by simp only [hc, hd, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

theorem evaluate_expansion (E : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    [Fintype Gal(E/F)] (b : Basis Gal(E/F) F E) (c : Gal(E/F) → Adeles F)
    (t : Gal(AlgebraicClosure F/F)) :
    evaluate ι v t (∑ i, (b i : AlgebraicClosure F) ⊗ₜ[F] c i) =
      ShapiroInterpolation.expand ((embedding ι v).comp E.toIntermediateField.val) b
        (fun i => algebraMap (Completion v) _ (atPlace v (c i))) (t.restrictNormal E) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_tmul, mul_comm, AlgHom.comp_apply]
  exact congrArg (fun a => algebraMap (Completion v) _ (atPlace v (c i)) * embedding ι v a)
    (AlgEquiv.restrictNormal_commutes t E (b i)).symm

/-- Evaluation over all places and all conjugates is jointly injective. -/
theorem ext {x y : GeometricAdeles F}
    (h : ∀ v t, evaluate ι v t x = evaluate ι v t y) : x = y := by
  obtain ⟨E, hE⟩ := exists_expansion (x - y)
  let := Fintype.ofFinite Gal(E/F)
  let b := conjugateBasis E
  obtain ⟨c, hc⟩ := hE E le_rfl b
  have hz (i : Gal(E/F)) : c i = 0 := by
    apply adeles_ext
    intro w
    let j := (embedding ι w).comp E.toIntermediateField.val
    have he : (fun k => algebraMap (Completion w) (AlgebraicClosure (Completion w))
        (atPlace w (c k))) = (fun _ => 0) := by
      apply (ShapiroInterpolation.expand_bijective j b).injective
      funext σ
      obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E) (AlgebraicClosure F) σ
      rw [show AlgEquiv.restrictNormalHom E t = t.restrictNormal E from rfl,
        ← evaluate_expansion, ← hc, map_sub, h, sub_self]
      simp [ShapiroInterpolation.expand]
    rw [map_zero]
    exact (map_eq_zero_iff _ (algebraMap (Completion w) (AlgebraicClosure (Completion w))).injective).mp
      (congrFun he i)
  apply sub_eq_zero.mp
  simp [hc, hz]

end Langlands.Endoscopy.Rigid.Global.GeometricAdeles

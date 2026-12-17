import Langlands.Ngo.Local.FixedWeilDescent
import Langlands.Ngo.Local.OrbitTorusDescentProof

/-! # Comparing the fixed Weil functor to equivariant characters -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GroupScheme CommutativeAlgebra.NormalizedCover Multiplicative

universe u v w t

variable {R C X : Type u} [CommRing R] [CommRing C] [Algebra R C] [AddCommGroup X]
    {W : Type w} [Group W] (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))

private def unpack {A T B : Type u} [CommRing A] [Algebra R A] [CommRing T] [CommRing B]
    [Algebra T B] (σ : W →* (B →ₐ[T] B)) (e : (C ⊗[R] A) ≃* B)
    (he : ∀ w z, e (FixedWeil.act ρ (CommAlgCat.of (CommRingCat.of R) A) w z) = σ w (e z)) :
    FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) A) ≃ orbitTorus σ τ where
  toFun q := ⟨(Units.map e.toMonoidHom).comp q.val, by
    intro w m
    apply Units.ext
    change e (q.val (ofAdd (τ w m)) : C ⊗[R] A) = σ w (e (q.val (ofAdd m) : C ⊗[R] A))
    rw [q.property w m]
    exact he _ _⟩
  invFun q := ⟨(Units.map e.symm.toMonoidHom).comp q.val, by
    intro w m
    apply Units.ext
    change e.symm (q.val (ofAdd (τ w m)) : B) = FixedWeil.act ρ
      (CommAlgCat.of (CommRingCat.of R) A) w (e.symm (q.val (ofAdd m) : B))
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply, q.property w m]
    rfl⟩
  left_inv q := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    exact Units.ext (e.symm_apply_apply (q.val m : C ⊗[R] A))
  right_inv q := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro m
    exact Units.ext (e.apply_symm_apply (q.val m : B))

variable (F : Type u) [Field F] [Algebra R F]

private def unpackGeneric : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) F) ≃
    orbitTorus (genericAction F ρ) τ :=
  unpack ρ τ (genericAction F ρ) (Algebra.TensorProduct.comm R C F).toMulEquiv (by
    intro w z
    change Algebra.TensorProduct.comm R C F
      (Algebra.TensorProduct.map (ρ w) (AlgHom.id R F) z) =
      genericAction F ρ w (Algebra.TensorProduct.comm R C F z)
    induction z using TensorProduct.inductionOn with
    | tmul c a => rfl
    | add a b ha hb => simp only [map_add, ha, hb])

private def unpackBase : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of R) R) ≃
    orbitTorus ρ τ :=
  unpack ρ τ ρ (Algebra.TensorProduct.rid R R C).toMulEquiv (by
    intro w z
    change Algebra.TensorProduct.rid R R C
      (Algebra.TensorProduct.map (ρ w) (AlgHom.id R R) z) =
      ρ w (Algebra.TensorProduct.rid R R C z)
    induction z using TensorProduct.inductionOn with
    | tmul c a => simp
    | add a b ha hb => simp only [map_add, ha, hb])

private theorem eval_pullback [Module.Finite R C] (z : C ⊗[R] F) :
    generic R F C (Algebra.TensorProduct.comm R (algebra R F C) F
      (Algebra.TensorProduct.map (pullback R F C) (AlgHom.id R F) z)) =
        Algebra.TensorProduct.comm R C F z := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    exact DFunLike.congr_fun (generic_pullback R F C) (a ⊗ₜ[R] c)
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem eval_restrict (z : algebra R F C ⊗[R] R) :
    generic R F C (Algebra.TensorProduct.comm R (algebra R F C) F
      (Algebra.TensorProduct.lTensor (S := algebra R F C) (algebra R F C) (Algebra.ofId R F) z)) =
        (Algebra.TensorProduct.rid R R (algebra R F C) z : F ⊗[R] C) := by
  induction z using TensorProduct.inductionOn with
  | tmul c a =>
    change generic R F C ((algebraMap R F a) ⊗ₜ[R] c) = _
    rw [Algebra.TensorProduct.rid_tmul]
    change algebraMap F (F ⊗[R] C) (algebraMap R F a) * (c : F ⊗[R] C) = a • (c : F ⊗[R] C)
    rw [← IsScalarTower.algebraMap_apply R F, Algebra.smul_def]
  | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]

private theorem transport_image {A B D : Type*} [Group A] [Group B] [Group D]
    (e : A ≃ B) (f : A →* D) (g : B →* D) (h : ∀ q, f q = g (e q)) (P : D → Prop)
    (hi : Function.Injective g) (hp : ∀ p, p ∈ g.range ↔ P p) :
    Function.Injective f ∧ ∀ p, p ∈ f.range ↔ P p := by
  constructor
  · intro a b hab
    exact e.injective (hi ((h a).symm.trans (hab.trans (h b))))
  intro p
  rw [← hp]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨e q, (h q).symm⟩
  · rintro ⟨q, rfl⟩
    exact ⟨e.symm q, by rw [h, e.apply_symm_apply]⟩

set_option maxHeartbeats 800000 in
theorem fixedWeilDescent : FixedWeilDescentStatement.{u,v,w,t} := by
  intro R F C X _ _ _ _ _ _ _ L _ _ _ _ _ _ W _ _ I _ ρ τ x θ π hd hx hθ hπ descends y pull res
  obtain ⟨hi, hg, hs⟩ := orbitTorusDescent.{u,u,v,w,t,u,u}
    (genericAction F ρ) τ x θ π hd hx hθ hπ
  obtain ⟨hi', hg'⟩ := transport_image (unpackGeneric ρ τ F) (weilGenericEval ρ τ x)
    (orbitPointEval (genericAction F ρ) τ x) (fun _ => rfl) descends hi hg
  obtain ⟨hj, hn⟩ := hs R
  obtain ⟨hj', hn'⟩ := transport_image (unpackBase (action F ρ) τ) (weilNormalizedEval ρ τ x)
    (integralOrbitPointEval (genericAction F ρ) τ R x) (fun _ => rfl)
    (fun p => descends p ∧ ∀ m, IsIntegral R (p m : L)) hj hn
  refine ⟨hi', hg', hj', hn', ?_, ?_⟩
  · intro q
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact congrArg x (eval_pullback F (q.val m : C ⊗[R] F))
  · intro q
    apply MonoidHom.ext
    intro m
    apply Units.ext
    exact congrArg x (eval_restrict F (q.val m : algebra R F C ⊗[R] R))

end Langlands.Ngo.Local

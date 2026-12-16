import Langlands.GroupScheme.FixedWeil
import Langlands.GroupScheme.AffineWeilTorusAdjunction

/-! # Change of cover in the fixed Weil group -/

noncomputable section
universe u v
open CategoryTheory
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {R B C X : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [AddCommGroup X] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (σ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
  (f : B →ₐ[R] C) (hf : ∀ w b, σ w (f b) = f (ρ w b))

include hf in
theorem coverMap_act (A : CommAlgCat.{u} (CommRingCat.of R)) (w : W) (z : B ⊗[R] A) :
    Algebra.TensorProduct.map f (AlgHom.id R A) (act ρ A w z) =
      act σ A w (Algebra.TensorProduct.map f (AlgHom.id R A) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b a => simp [act, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Pull an equivariant point back along the map of covers with ring map `f`. -/
def coverMapHom (hf : ∀ w b, σ w (f b) = f (ρ w b))
    (A : CommAlgCat.{u} (CommRingCat.of R)) : points ρ τ A →* points σ τ A :=
  ((MonoidHom.compHom (Units.map (Algebra.TensorProduct.map f (AlgHom.id R A)).toMonoidHom)).comp
    (points ρ τ A).subtype).codRestrict _ (by
      intro χ w x
      apply Units.ext
      change Algebra.TensorProduct.map f (AlgHom.id R A) (χ.val (.ofAdd (τ w x)) : B ⊗[R] A) =
        act σ A w (Algebra.TensorProduct.map f (AlgHom.id R A) (χ.val (.ofAdd x) : B ⊗[R] A))
      rw [χ.property w x]
      exact coverMap_act ρ σ f hf A w _)

/-- Change of cover as a natural transformation on affine test algebras. -/
def coverMap (hf : ∀ w b, σ w (f b) = f (ρ w b)) :
    pointFunctor ρ τ ⟶ pointFunctor σ τ where
  app A := GrpCat.ofHom (coverMapHom ρ σ τ f hf A)
  naturality {A D} g := by
    apply GrpCat.ext
    intro χ
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    let h : A →ₐ[R] D := g.hom
    let z : B ⊗[R] A := (χ.val x : B ⊗[R] A)
    change Algebra.TensorProduct.map f (AlgHom.id R D)
        (Algebra.TensorProduct.map (AlgHom.id R B) h z) =
      Algebra.TensorProduct.map (AlgHom.id R C) h
        (Algebra.TensorProduct.map f (AlgHom.id R A) z)
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp,
      ← Algebra.TensorProduct.map_comp]
    rfl

theorem coverMapHom_bijective (A : CommAlgCat.{u} (CommRingCat.of R))
    (h : Function.Bijective (Algebra.TensorProduct.map f (AlgHom.id R A))) :
    Function.Bijective (coverMapHom ρ σ τ f hf A) := by
  let e := AlgEquiv.ofBijective _ h
  constructor
  · intro χ ψ he
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    apply Units.ext
    apply h.1
    exact congrArg (fun p : points σ τ A => (p.val x : C ⊗[R] A)) he
  · intro ψ
    refine ⟨⟨(Units.map e.symm.toAlgHom.toMonoidHom).comp ψ.val, ?_⟩, ?_⟩
    · intro w x
      apply Units.ext
      change e.symm (ψ.val (.ofAdd (τ w x)) : C ⊗[R] A) =
        act ρ A w (e.symm (ψ.val (.ofAdd x) : C ⊗[R] A))
      apply e.injective
      have he (z : B ⊗[R] A) : e (act ρ A w z) = act σ A w (e z) :=
        coverMap_act ρ σ f hf A w z
      rw [he, e.apply_symm_apply, e.apply_symm_apply, ψ.property w x]
      rfl
    · apply Subtype.ext
      apply MonoidHom.ext
      intro x
      apply Units.ext
      exact e.apply_symm_apply (ψ.val x : C ⊗[R] A)

variable (S : Type u) [CommRing S] [Algebra R S]

/-- Invertibility after base change to `S` persists over any `S`-algebra. -/
theorem coverTensor_bijective
    (h : Function.Bijective (Algebra.TensorProduct.lTensor (S := S) S f))
    (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A] :
    Function.Bijective (Algebra.TensorProduct.map f (AlgHom.id R A)) := by
  let i := Algebra.TensorProduct.comm R B A
  let j := Algebra.TensorProduct.comm R A C
  let a := Algebra.TensorProduct.cancelBaseChange R S S A B
  let b := Algebra.TensorProduct.cancelBaseChange R S S A C
  let m := Algebra.TensorProduct.map (AlgHom.id S A) (Algebra.TensorProduct.lTensor (S := S) S f)
  have hm : Function.Bijective m := Algebra.TensorProduct.map_bijective Function.bijective_id h
  have eq : ⇑(Algebra.TensorProduct.map f (AlgHom.id R A)) = j ∘ b ∘ m ∘ a.symm ∘ i := by
    funext z
    simp only [Function.comp_apply]
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp [i, j, a, b, m, Algebra.TensorProduct.lTensor]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [eq]
  exact j.bijective.comp (b.bijective.comp (hm.comp (a.symm.bijective.comp i.bijective)))

/-- If the map of covers is an isomorphism over `S`, so is the map of fixed
Weil groups on the entire category of `S`-algebras. -/
def coverIso (hf : ∀ w b, σ w (f b) = f (ρ w b))
    (h : Function.Bijective (Algebra.TensorProduct.lTensor (S := S) S f)) :
    AffineWeil.restrictScalars R S ⋙ pointFunctor ρ τ ≅
      AffineWeil.restrictScalars R S ⋙ pointFunctor σ τ := by
  let t := Functor.whiskerLeft (AffineWeil.restrictScalars R S) (coverMap ρ σ τ f hf)
  haveI (A : CommAlgCat.{u} (CommRingCat.of S)) : IsIso (t.app A) := by
    let : Algebra R A := Algebra.compHom A (algebraMap R S)
    have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
    rw [ConcreteCategory.isIso_iff_bijective]
    exact coverMapHom_bijective ρ σ τ f hf _ (coverTensor_bijective f S h A)
  haveI : IsIso t := NatIso.isIso_of_isIso_app t
  exact asIso t

@[simp] theorem coverIso_hom
    (h : Function.Bijective (Algebra.TensorProduct.lTensor (S := S) S f)) :
    (coverIso ρ σ τ f S hf h).hom =
      Functor.whiskerLeft (AffineWeil.restrictScalars R S) (coverMap ρ σ τ f hf) := rfl

end Langlands.GroupScheme.FixedWeil

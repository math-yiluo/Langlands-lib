import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationBlockMinors

/-! # The exterior tensor under restriction to two coordinate blocks -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.TranslationSplit
open Langlands.Archimedean.JacquetTranslation Module
open scoped TensorProduct Matrix
open private translationTensorMatrix from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule

section BasisMap
variable {I J X Y : Type} [AddCommMonoid X] [Module ℂ X] [AddCommMonoid Y] [Module ℂ Y]
  (b : Basis I ℂ X) (c : Basis J ℂ Y) (f : I → J)

private def extendBasis : X →ₗ[ℂ] Y := b.constr ℂ (fun i => c (f i))

private theorem extendBasis_coord (hf : Function.Injective f) (x : X) (i : I) :
    c.repr (extendBasis b c f x) (f i) = b.repr x i := by
  classical
  suffices (c.coord (f i)).comp (extendBasis b c f) = b.coord i from LinearMap.congr_fun this x
  apply b.ext
  intro j
  simp [extendBasis, Finsupp.single_apply, hf.eq_iff]

private theorem extendBasis_off {j : J} (hj : j ∉ Set.range f) (x : X) :
    c.repr (extendBasis b c f x) j = 0 := by
  classical
  suffices (c.coord j).comp (extendBasis b c f) = 0 from LinearMap.congr_fun this x
  apply b.ext
  intro i
  have h : f i ≠ j := fun he => hj ⟨i,he⟩
  simp [extendBasis, h]

private theorem extendBasis_injective (hf : Function.Injective f) :
    Function.Injective (extendBasis b c f) := by
  intro x y he
  apply b.repr.injective
  ext i
  rw [← extendBasis_coord b c f hf, he, extendBasis_coord b c f hf]

private theorem extendBasis_intertwines (hf : Function.Injective f) (A : Module.End ℂ X) (B : Module.End ℂ Y)
    (h : ∀ i j, c.repr (B (c (f i))) (f j) = b.repr (A (b i)) j)
    (hs : ∀ i j, c.repr (B (c (f i))) j ≠ 0 → j ∈ Set.range f) (x : X) :
    extendBasis b c f (A x) = B (extendBasis b c f x) := by
  suffices (extendBasis b c f).comp A = B.comp (extendBasis b c f) from LinearMap.congr_fun this x
  apply b.ext
  intro i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, show extendBasis b c f (b i) = c (f i) by
    rw [extendBasis, Basis.constr_basis]]
  apply c.repr.injective
  ext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨l,rfl⟩ := hj
    rw [extendBasis_coord b c f hf, h]
  · rw [extendBasis_off b c f hj]
    exact (not_ne_iff.mp (fun hn => hj (hs i j hn))).symm
end BasisMap

variable {n a b p q m : ℕ} (d : TranslationSplit n a b)

/-- Join both the exterior and the dual indices in every tensor slot. -/
def tensorIndex (u : TranslationTensorIndex a p m × TranslationTensorIndex b q m) :
    TranslationTensorIndex n (p+q) m := fun j =>
  (d.join (u.1 j).1 (u.2 j).1, d.join (u.1 j).2 (u.2 j).2)

theorem tensorIndex_injective : Function.Injective (d.tensorIndex (p := p) (q := q) (m := m)) := by
  intro x y he
  have h j := d.join_injective (congrArg Prod.fst (congrFun he j))
  have t j := d.join_injective (congrArg Prod.snd (congrFun he j))
  exact Prod.ext (funext fun j => Prod.ext (h j).1 (t j).1) (funext fun j => Prod.ext (h j).2 (t j).2)

local notation "A" => translationTensorBasis a p m
local notation "B" => translationTensorBasis b q m
local notation "C" => translationTensorBasis n (p+q) m

/-- The basis inclusion before changing to paired coordinates. -/
def tensorInclusion (p q m : ℕ) :
    TranslationTensor a p m ⊗[ℂ] TranslationTensor b q m →ₗ[ℂ] TranslationTensor n (p+q) m :=
  extendBasis ((translationTensorBasis a p m).tensorProduct (translationTensorBasis b q m))
    (translationTensorBasis n (p+q) m) d.tensorIndex

theorem tensorInclusion_injective : Function.Injective (d.tensorInclusion p q m) :=
  extendBasis_injective _ _ _ d.tensorIndex_injective

local notation "G" => Langlands.GeneralLinear n ℂ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

/-- Column support on each of the two coordinate subspaces. -/
def Preserves (M : Mat) : Prop :=
  (∀ i j, M i (d.left j) ≠ 0 → ∃ k, d.left k = i) ∧
  (∀ i j, M i (d.right j) ≠ 0 → ∃ k, d.right k = i)

private theorem coefficient_support (g : G) (hg : d.Preserves (g : Mat)) (hi : d.Preserves (↑g⁻¹ : Mat)ᵀ)
    (u : TranslationTensorIndex a p m × TranslationTensorIndex b q m)
    (v : TranslationTensorIndex n (p+q) m)
    (h : (C).repr (translationTensorRep n (p+q) m g (C (d.tensorIndex u))) v ≠ 0) :
    v ∈ Set.range (d.tensorIndex (p := p) (q := q)) := by
  rw [translationTensorMatrix, Finset.prod_ne_zero_iff] at h
  have hl (j : Fin m) := (mul_ne_zero_iff.mp (h j (Finset.mem_univ _))).1
  have hr (j : Fin m) := (mul_ne_zero_iff.mp (h j (Finset.mem_univ _))).2
  choose L R hLR using fun j => d.support _ hg.1 hg.2 (v j).1 (u.1 j).1 (u.2 j).1 (hl j)
  choose L' R' hLR' using fun j => d.support _ hi.1 hi.2 (v j).2 (u.1 j).2 (u.2 j).2
    (by rw [minorMat_transpose]; exact hr j)
  exact ⟨(fun j => (L j,L' j), fun j => (R j,R' j)), funext fun j => Prod.ext (hLR j) (hLR' j)⟩

variable (g : Langlands.GeneralLinear n ℂ) (l : Langlands.GeneralLinear a ℂ) (r : Langlands.GeneralLinear b ℂ)

/-- The block matrix and its inverse in the given coordinates. -/
def Restricts : Prop :=
  d.Preserves (g : Mat) ∧ d.Preserves (↑g⁻¹ : Mat)ᵀ ∧
  (g : Mat).submatrix d.left d.left = (l : Matrix (Fin a) (Fin a) ℂ) ∧ (g : Mat).submatrix d.right d.right = (r : Matrix (Fin b) (Fin b) ℂ) ∧
  (↑g⁻¹ : Mat).submatrix d.left d.left = (↑l⁻¹ : Matrix (Fin a) (Fin a) ℂ) ∧ (↑g⁻¹ : Mat).submatrix d.right d.right = (↑r⁻¹ : Matrix (Fin b) (Fin b) ℂ)

private theorem factor (h : d.Restricts g l r)
    (u v : TranslationTensorIndex a p m × TranslationTensorIndex b q m) :
    (C).repr (translationTensorRep n (p+q) m g (C (d.tensorIndex u))) (d.tensorIndex v) =
      ((A).tensorProduct B).repr (TensorProduct.map (translationTensorRep a p m l)
        (translationTensorRep b q m r) (((A).tensorProduct B) u)) v := by
  obtain ⟨hg,hi,h1,h2,h3,h4⟩ := h
  have hg0 (i j) : (g : Mat) (d.right i) (d.left j) = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := hg.1 _ _ hn
    exact (d.sep x i).ne hx
  have hi0 (i j) : (↑g⁻¹ : Mat) (d.right i) (d.left j) = 0 := by
    by_contra hn
    obtain ⟨x,hx⟩ := hi.2 (d.left j) i hn
    exact (d.sep j x).ne hx.symm
  rcases u with ⟨u₁,u₂⟩
  rcases v with ⟨v₁,v₂⟩
  rw [Basis.tensorProduct_apply', TensorProduct.map_tmul, Basis.tensorProduct_repr_tmul_apply,
    translationTensorMatrix, translationTensorMatrix, translationTensorMatrix, smul_eq_mul, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [tensorIndex, d.minor_join _ hg0, d.minor_join _ hi0, h1, h2, h3, h4]
  ring

def RealTranslationTensorInclusionStatement (p q m : ℕ) : Prop :=
  d.Restricts g l r → Function.Injective (d.tensorInclusion p q m) ∧
    ∀ x, d.tensorInclusion p q m (TensorProduct.map (translationTensorRep a p m l)
      (translationTensorRep b q m r) x) = translationTensorRep n (p+q) m g (d.tensorInclusion p q m x)

theorem realTranslationTensorInclusion (p q m : ℕ) :
    RealTranslationTensorInclusionStatement d g l r p q m := by
  intro h
  exact ⟨d.tensorInclusion_injective, extendBasis_intertwines _ _ _ d.tensorIndex_injective _ _
    (d.factor g l r h) (d.coefficient_support g h.1 h.2.1)⟩

#check RealTranslationTensorInclusionStatement
end Langlands.NormalizedIntertwining.Archimedean.TranslationSplit

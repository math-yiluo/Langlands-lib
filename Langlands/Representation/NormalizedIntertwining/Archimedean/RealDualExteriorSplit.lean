import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationTensorInclusion
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealShiftedWedgeModule

/-! # Dual exterior powers on two ordered sets of coordinates -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.TranslationSplit
open Langlands.Archimedean.JacquetTranslation Module HighestStep
open scoped TensorProduct Matrix
open private extendBasis extendBasis_injective extendBasis_intertwines from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationTensorInclusion

variable {n a b p q r : ℕ} (d : TranslationSplit n a b)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

abbrev dualWedge (n p : ℕ) := Dual ℂ (Wedge n p)
abbrev dualBasis (n p : ℕ) := (extBasis n p).dualBasis

/-- Pullback by the exterior power of an arbitrary matrix. -/
def dualPull (p : ℕ) (X : Mat) : End ℂ (dualWedge n p) :=
  (exteriorPower.map p (Matrix.toLinAlgEquiv' X)).dualMap

theorem dualPull_coefficient (X : Mat) (S T : Sub n p) :
    (dualBasis n p).repr (dualPull p X (dualBasis n p S)) T = minorMat X S T := by
  rw [dualBasis,Basis.dualBasis_repr,minorMat,LinearMap.toMatrix_apply]
  simp only [dualPull,LinearMap.dualMap_apply,Basis.coe_dualBasis,Basis.coord_apply]
  rfl

def dualIndex (u : Sub a p × Sub b q) : Sub n (p+q) := d.join u.1 u.2

theorem dualIndex_injective : Function.Injective (d.dualIndex (p := p) (q := q)) := by
  intro u v h
  exact Prod.ext (d.join_injective h).1 (d.join_injective h).2

/-- The two-block map on dual wedge monomials, with left entries first. -/
def dualInclusion (p q : ℕ) : dualWedge a p ⊗[ℂ] dualWedge b q →ₗ[ℂ] dualWedge n (p+q) :=
  extendBasis ((dualBasis a p).tensorProduct (dualBasis b q)) (dualBasis n (p+q)) d.dualIndex

theorem dualInclusion_injective : Function.Injective (d.dualInclusion p q) :=
  extendBasis_injective _ _ _ d.dualIndex_injective

theorem dualInclusion_basis (S : Sub a p) (T : Sub b q) :
    d.dualInclusion p q (dualBasis a p S ⊗ₜ[ℂ] dualBasis b q T) =
      dualBasis n (p+q) (d.join S T) := by
  rw [← Basis.tensorProduct_apply,dualInclusion,extendBasis,Basis.constr_basis]
  rfl

theorem dualInclusion_pull (X : Mat) (hX : d.Preserves Xᵀ)
    (Y : Matrix (Fin a) (Fin a) ℂ) (Z : Matrix (Fin b) (Fin b) ℂ)
    (hl : X.submatrix d.left d.left = Y) (hr : X.submatrix d.right d.right = Z)
    (x : dualWedge a p ⊗[ℂ] dualWedge b q) :
    d.dualInclusion p q (TensorProduct.map (dualPull p Y) (dualPull q Z) x) =
      dualPull (p+q) X (d.dualInclusion p q x) := by
  have hz (i j) : X (d.right i) (d.left j) = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := hX.2 (d.left j) i hn
    exact (d.sep j k).ne hk.symm
  refine extendBasis_intertwines _ _ _ d.dualIndex_injective _ _ ?_ ?_ x
  · intro u v
    rw [Basis.tensorProduct_apply',TensorProduct.map_tmul,Basis.tensorProduct_repr_tmul_apply,
      dualPull_coefficient,dualPull_coefficient,dualPull_coefficient,dualIndex,dualIndex,
      d.minor_join _ hz,hl,hr,smul_eq_mul,mul_comm]
  · intro u v h
    rw [dualPull_coefficient,dualIndex] at h
    obtain ⟨s,t,he⟩ := d.support Xᵀ hX.1 hX.2 v u.1 u.2 (by rw [minorMat_transpose]; exact h)
    exact ⟨(s,t),he⟩

/-- Both coordinate ranges together cover the ambient space. -/
def Covers : Prop := ∀ i, (∃ j, d.left j = i) ∨ (∃ j, d.right j = i)

private theorem join_eq (hd : d.Covers) (S : Sub n r) :
    ∃ (p q : ℕ) (e : p+q = r) (T : Sub a p) (U : Sub b q), (e ▸ d.join T U : Sub n r) = S := by
  let t := S.val.preimage d.left.toEmbedding d.left.injective.injOn
  let u := S.val.preimage d.right.toEmbedding d.right.injective.injOn
  let T : Sub a t.card := ⟨t,rfl⟩
  let U : Sub b u.card := ⟨u,rfl⟩
  have he : (d.join T U).val = S.val := by
    ext x
    rw [d.mem_join]
    constructor
    · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
      · change i ∈ S.val.preimage d.left.toEmbedding d.left.injective.injOn at hi
        exact Finset.mem_preimage.mp hi
      · change j ∈ S.val.preimage d.right.toEmbedding d.right.injective.injOn at hj
        exact Finset.mem_preimage.mp hj
    · intro h
      rcases hd x with ⟨i,rfl⟩|⟨j,rfl⟩
      · exact Or.inl ⟨i,(Finset.mem_preimage (hf := d.left.toEmbedding.injective.injOn)).mpr h,rfl⟩
      · exact Or.inr ⟨j,(Finset.mem_preimage (hf := d.right.toEmbedding.injective.injOn)).mpr h,rfl⟩
  have e : t.card + u.card = r := (d.join T U).property.symm.trans
    ((congrArg Finset.card he).trans S.property)
  refine ⟨_,_,e,T,U,?_⟩
  have aux {k l : ℕ} (h : k = l) (x : Sub n k) (y : Sub n l) (hh : x.val = y.val) :
      (h ▸ x : Sub n l) = y := by subst l; exact Subtype.ext hh
  exact aux e _ _ he

/-- The same inclusion with a prescribed total exterior degree. -/
def dualInclusionAt (e : p+q = r) : dualWedge a p ⊗[ℂ] dualWedge b q →ₗ[ℂ] dualWedge n r :=
  e ▸ d.dualInclusion p q

theorem dualInclusion_span (hd : d.Covers) (W : Submodule ℂ (dualWedge n r))
    (hW : ∀ p q (e : p+q = r), LinearMap.range (d.dualInclusionAt e) ≤ W) : W = ⊤ := by
  apply top_unique
  rw [← (dualBasis n r).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  obtain ⟨p,q,rfl,T,U,h⟩ := d.join_eq hd S
  change d.join T U = S at h
  subst S
  exact hW p q rfl ⟨_,d.dualInclusion_basis T U⟩

/-- The blockwise dual exterior powers embed by a pullback-equivariant map and
span the full degree when the coordinates are exhausted. -/
def RealDualExteriorSplit : Prop :=
  ∀ {n a b : ℕ} (d : TranslationSplit n a b),
    (∀ p q, Function.Injective (d.dualInclusion p q) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℂ), d.Preserves Xᵀ → ∀ x,
        d.dualInclusion p q (TensorProduct.map (dualPull p (X.submatrix d.left d.left))
          (dualPull q (X.submatrix d.right d.right)) x) = dualPull (p+q) X (d.dualInclusion p q x)) ∧
    (d.Covers → ∀ r (W : Submodule ℂ (dualWedge n r)),
      (∀ p q (e : p+q = r), LinearMap.range (d.dualInclusionAt e) ≤ W) → W = ⊤)

theorem realDualExteriorSplit : RealDualExteriorSplit := by
  intro n a b d
  exact ⟨fun _ _ => ⟨d.dualInclusion_injective,fun X h => d.dualInclusion_pull X h _ _ rfl rfl⟩,
    fun hd _ W => d.dualInclusion_span hd W⟩

#check RealDualExteriorSplit
end Langlands.NormalizedIntertwining.Archimedean.TranslationSplit

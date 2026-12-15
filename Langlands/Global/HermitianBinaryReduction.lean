import Langlands.Global.AdelicColumnGram
import Langlands.Global.HermitianBinaryPair

/-! # Compact bounds for columns of fixed binary Hermitian Gram matrix -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open MeasureTheory Module Set Langlands.Shimura
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

section Compact
variable {B D : Type} [Ring B] [Algebra ℚ B] [Ring D] [Algebra ℚ D]
    [TopologicalSpace D] [IsTopologicalRing D] (e : B →ₐ[ℚ] D)
    (p : D × D → D × D → D)

private theorem compact_binary_changes (hp : Continuous (fun z : (D × D) × (D × D) => p z.1 z.2))
    {U : Set (D × D)} {T : Set (B × B)} {P : Set B} (hU : IsCompact U) (hT : T.Finite) (hP : P.Finite) :
    ∃ V : Set (D × D), IsCompact V ∧ U ⊆ V ∧ ∀ x ∈ U, ∀ y ∈ U,
      (∀ a ∈ T, combineColumns x y (e a.1,e a.2) ∈ V) ∧
      ∀ d ∈ P, isotropicCorrection p (2 : ℚ)⁻¹ x (columnRight y (e d)) ∈ V := by
  let f : (D × D) × (D × D) × (D × D) → D × D := fun z => combineColumns z.1 z.2.1 z.2.2
  have hf : Continuous f := by unfold f combineColumns columnRight; fun_prop
  let W := f '' (U ×ˢ U ×ˢ ((fun a : B × B => (e a.1,e a.2)) '' T))
  have hW : IsCompact W := (hU.prod (hU.prod (hT.image _).isCompact)).image hf
  let j : (D × D) × D → D × D := fun z => columnRight z.1 z.2
  have hj : Continuous j := by unfold j columnRight; fun_prop
  let Y := j '' (U ×ˢ (e '' P))
  have hY : IsCompact Y := (hU.prod (hP.image _).isCompact).image hj
  let f' : (D × D) × (D × D) → D × D := fun z => isotropicCorrection p (2 : ℚ)⁻¹ z.1 z.2
  have hf' : Continuous f' := by
    have hc : Continuous (fun z : (D × D) × (D × D) => -((2 : ℚ)⁻¹ • p z.2 z.2)) := by
      simp only [Algebra.smul_def]
      exact (continuous_const.mul (hp.comp (continuous_snd.prodMk continuous_snd))).neg
    exact continuous_snd.add (hj.comp (continuous_fst.prodMk hc))
  refine ⟨_,hU.union (hW.union ((hU.prod hY).image hf')),subset_union_left,?_⟩
  intro x hx y hy
  refine ⟨fun a ha => Or.inr (Or.inl ⟨(x,y,_),⟨hx,hy,_,ha,rfl⟩,rfl⟩),?_⟩
  intro d hd
  exact Or.inr (Or.inr ⟨(x,_),⟨hx,(y,_),⟨hy,_,hd,rfl⟩,rfl⟩,rfl⟩)

variable (f : B × B → D × D)
    (hf : ∀ x y, f (x+y) = f x + f y) (hr : ∀ x d, f (columnRight x d) = columnRight (f x) (e d))
omit [TopologicalSpace D] [IsTopologicalRing D]
include hf hr in
private theorem transport_combine (x y a : B × B) : f (combineColumns x y a) =
    combineColumns (f x) (f y) (e a.1,e a.2) := by rw [combineColumns,hf,hr,hr]; rfl

include hf hr in
private theorem transport_correction (q : B × B → B × B → B)
    (h : ∀ y, p (f y) (f y) = e (q y y)) (x y : B × B) (d : B) :
    f (isotropicCorrection q (2 : ℚ)⁻¹ x (columnRight y d)) =
      isotropicCorrection p (2 : ℚ)⁻¹ (f x) (columnRight (f y) (e d)) := by
  rw [isotropicCorrection,hf,hr x,map_neg,map_smul,← h,hr]
  rfl

end Compact
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A)
local notation "Xf" => (Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩

variable (q : B × B → B × B → B)
    (p : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) → (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) → (ℝ ⊗[ℚ] B))
    (w : (Af ⊗[ℚ] B × Af ⊗[ℚ] B) → (Af ⊗[ℚ] B × Af ⊗[ℚ] B) → (Af ⊗[ℚ] B))
variable {d : ℕ} (b : Basis (Fin d) ℚ (B × B))

/-- The transformed rational columns have uniformly bounded finite components
and real components after reciprocal scaling, with a prescribed Gram triple. -/
def HasBinaryReduction (u v : B × B) : Prop :=
  ∃ (U : Set X) (K : Set Xf), IsCompact U ∧ IsCompact K ∧
    ∀ (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf), MeasurePreserving (Prod.map g k) (columnHaar b) (columnHaar b) →
      RealizesColumnGram q p w g k →
      (∀ x d, g (columnRight x d) = columnRight (g x) d) →
      (∀ x d, k (columnRight x d) = columnRight (k x) d) →
      ∃ (s : ℝ) (x y : B × B), 1 ≤ s ∧ (s = 1 ∨ HyperbolicColumns q u v) ∧
        columnGramTriple q x y = columnGramTriple q u v ∧
        k (columnAtFinite x) ∈ K ∧ k (columnAtFinite y) ∈ K ∧
        s • g (columnAtReal x) ∈ U ∧ s⁻¹ • g (columnAtReal y) ∈ U

variable (hp : Continuous (fun z : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B) => p z.1 z.2))
    (hw : Continuous (fun z : (Af ⊗[ℚ] B × Af ⊗[ℚ] B) × (Af ⊗[ℚ] B × Af ⊗[ℚ] B) => w z.1 z.2))
    (hscl : ∀ (r s : ℝ) (x y : (ℝ ⊗[ℚ] B × ℝ ⊗[ℚ] B)), p (r • x) (s • y) = (r*s) • p x y)

include hscl in
omit [Module.Finite ℚ B] in
private theorem scale_correction {s : ℝ} (hs : s ≠ 0) (x y : X) :
    s⁻¹ • isotropicCorrection p (2 : ℚ)⁻¹ x y =
      isotropicCorrection p (2 : ℚ)⁻¹ (s • x) (s⁻¹ • y) := by
  rw [isotropicCorrection,smul_add,isotropicCorrection,hscl,smul_comm (2 : ℚ)⁻¹]
  congr 1
  ext <;> simp only [columnRight,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,
      ← smul_neg,smul_mul_assoc] <;>
    rw [smul_comm (2 : ℚ)⁻¹ s, ← mul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]

include hp hw hscl in
theorem hasBinaryReduction [IsSimpleRing B] (hdiv : ∀ a : B, a ≠ 0 → IsUnit a)
    {σ : AlgebraInvolution ℚ B} (hq : IsHermitianColumnPair σ q) {u v : B × B}
    (href : IsColumnReference q u v) : HasBinaryReduction q p w b u v := by
  obtain ⟨U,K,S,hU,hK,hS,h⟩ := hasAdelicColumnGram q p w hp hw hscl b hdiv
  obtain ⟨T,P,hT,hP,hc⟩ := hq.finite_changes hdiv href hS
  let e := (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
  let l := (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  obtain ⟨V,hV,hUV,hv⟩ := compact_binary_changes e p hp hU hT hP
  obtain ⟨J,hJ,hKJ,hj⟩ := compact_binary_changes l w hw hK hT hP
  refine ⟨V,J,hV,hJ,?_⟩
  intro g k hm he hg hk
  let r := fun x => g (columnAtReal x)
  let f := fun x => k (columnAtFinite x)
  have hr (x y) : r (x+y) = r x + r y := by
    unfold r
    rw [← map_add]; simp [columnAtReal,TensorProduct.tmul_add]
  have hf (x y) : f (x+y) = f x + f y := by
    unfold f
    rw [← map_add]; simp [columnAtFinite,TensorProduct.tmul_add]
  have hr' (x d) : r (columnRight x d) = columnRight (r x) (e d) := by
    unfold r
    rw [← hg]
    simp [columnAtReal,columnRight,e,Algebra.TensorProduct.tmul_mul_tmul]
  have hf' (x d) : f (columnRight x d) = columnRight (f x) (l d) := by
    unfold f
    rw [← hk]
    simp [columnAtFinite,columnRight,l,Algebra.TensorProduct.tmul_mul_tmul]
  obtain ⟨s,x,y,hs,hi,hx,hy,hxr,hyr,hxx,hxy,hyy⟩ := h g k hm he
  have hj' := hj _ hx _ hy
  have hv' := hv _ hxr _ hyr
  rcases hc s x y hi hxx hxy hyy with ⟨rfl,a,ha,c,hc,heq⟩ | ⟨hu,t,ht,heq⟩
  · simp only [inv_one,one_smul] at hv'
    have hF (a) (ha : a ∈ T) : f (combineColumns x y a) ∈ J := by
      rw [transport_combine l f hf hf']; exact hj'.1 a ha
    have hR (a) (ha : a ∈ T) : r (combineColumns x y a) ∈ V := by
      rw [transport_combine e r hr hr']; exact hv'.1 a ha
    exact ⟨1,_,_,le_rfl,Or.inl rfl,heq,hF a ha,hF c hc,by simpa using hR a ha,by simpa using hR c hc⟩
  · refine ⟨s,_,_,hs,Or.inr hu,heq,hKJ hx,?_,hUV hxr,?_⟩
    · change f _ ∈ J
      rw [transport_correction l w f hf hf' q (fun z => (he z z).2)]
      exact hj'.2 t ht
    · change s⁻¹ • r _ ∈ V
      rw [transport_correction e p r hr hr' q (fun z => (he z z).1),
        scale_correction p hscl (zero_lt_one.trans_le hs).ne']
      have hrm : s⁻¹ • columnRight (r y) (e t) = columnRight (s⁻¹ • r y) (e t) := by
        ext <;> simp [columnRight]
      rw [hrm]
      exact hv'.2 t ht

end Langlands.Global.WeilSiegel

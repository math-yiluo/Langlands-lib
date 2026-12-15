import Langlands.Global.HermitianBinaryReduction
import Langlands.Global.IntegralFiniteAdeles
/-! # Dyadic multiplicity for binary Hermitian reduction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open MeasureTheory Module Set Langlands.Shimura
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel
open FiniteAdelicGL

section Algebra
variable {B : Type} [Ring B] [Algebra ℚ B] {σ : AlgebraInvolution ℚ B}
  {q : B × B → B × B → B} {u v x y : B × B} {z : B}

private theorem many_shears (h : IsHermitianColumnPair σ q) (hz : σ z = -z) (hnz : z ≠ 0)
    {n : ℕ} (hn : n = 0 ∨ HyperbolicColumns q u v)
    (hxy : columnGramTriple q x y = columnGramTriple q u v) :
    let f := fun i : Fin (2^n) => y + columnRight x (i.val • z)
    Function.Injective f ∧ ∀ i, columnGramTriple q x (f i) = columnGramTriple q u v := by
  intro f
  rcases hn with rfl|hh
  · have hi (i : Fin (2^0)) : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    exact ⟨fun i j _ => Fin.ext ((hi i).trans (hi j).symm),fun i => by
      have h0 : columnRight x (i.val • z) = 0 := by ext <;> simp [columnRight]
      simpa only [f,h0,add_zero] using hxy⟩
  simp only [columnGramTriple, Prod.mk.injEq, hh.1, hh.2.1, hh.2.2] at hxy
  obtain ⟨hxx,hxy,hyy⟩ := hxy
  have hyx : q y x = 1 := by rw [← h.swap,hxy,σ.apply_one]
  have hm (i : Fin (2^n)) : q y (f i) = (i.val : ℚ) • z := by
    rw [Nat.cast_smul_eq_nsmul]; simp [f,h.add_right,h.right,hyy,hyx]
  constructor
  · intro i j hij
    have he := congrArg (q y) hij
    rw [hm,hm] at he
    exact Fin.ext (Nat.cast_injective (R := ℚ) ((smul_left_injective ℚ hnz) he))
  · intro i
    have hs : σ (i.val • z) = -(i.val • z) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, σ.apply_smul, hz, smul_neg]
    have hx : q x (f i) = 1 := by simp [f,h.add_right,h.right,hxx,hxy]
    have hf : q (f i) (f i) = 0 := by
      change q (y + _) (f i) = 0
      rw [h.add_left, hm, Nat.cast_smul_eq_nsmul, h.left, hx, hs, mul_one, add_neg_cancel]
    simp only [columnGramTriple,hxx,hx,hf,hh.1,hh.2.1,hh.2.2]

end Algebra

private theorem bounded_shears {R D : Type} [CommRing R] [TopologicalSpace R]
    [Ring D] [TopologicalSpace D] [IsTopologicalRing D] [Algebra R D] [ContinuousSMul R D]
    (z : D) {U : Set (D × D)} {T : Set R} (hU : IsCompact U) (hT : IsCompact T) :
    ∃ V : Set (D × D), IsCompact V ∧ U ⊆ V ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ t ∈ T, y + columnRight x (t • z) ∈ V := by
  let F := fun p : (D × D) × (D × D) × R => p.2.1 + columnRight p.1 (p.2.2 • z)
  have hf : Continuous F := by unfold F columnRight; fun_prop
  exact ⟨U ∪ F '' (U ×ˢ U ×ˢ T),hU.union ((hU.prod (hU.prod hT)).image hf),
    subset_union_left,fun x hx y hy t ht => Or.inr ⟨(x,y,t),⟨hx,hy,ht⟩,rfl⟩⟩

private theorem round_scale {s : ℝ} (hs : 1 ≤ s) :
    ∃ n : ℕ, (s = 1 → n = 0) ∧ (2:ℝ)^n / s ∈ Icc (0:ℝ) 2 ∧ s / (2:ℝ)^n ∈ Icc (0:ℝ) 2 := by
  by_cases h : s = 1
  · subst s; exact ⟨0,fun _ => rfl,by norm_num,by norm_num⟩
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hs (show (1:ℝ) < 2 by norm_num)
  have hp := zero_lt_one.trans_le hs
  rw [pow_succ] at hu
  refine ⟨n,fun he => False.elim (h he),⟨by positivity,?_⟩,by positivity,?_⟩
  · exact (div_le_one_of_le₀ hl hp.le).trans (by norm_num)
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith)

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

/-- At a common dyadic scale there are at least as many choices of the
second column as the scale, all with the prescribed Gram data. -/
def HasBinaryMultiplicity (u v : B × B) : Prop :=
  ∃ (U : Set X) (K : Set Xf), IsCompact U ∧ IsCompact K ∧
    ∀ (g : X ≃ₗ[ℝ] X) (k : Xf ≃ₜ+ Xf), MeasurePreserving (Prod.map g k) (columnHaar b) (columnHaar b) →
      RealizesColumnGram q p w g k →
      (∀ x d, g (columnRight x d) = columnRight (g x) d) →
      (∀ x d, k (columnRight x d) = columnRight (k x) d) →
      ∃ (n : ℕ) (x : B × B) (f : Fin (2^n) → B × B), (n = 0 ∨ HyperbolicColumns q u v) ∧
        Function.Injective f ∧ k (columnAtFinite x) ∈ K ∧ (2:ℝ)^n • g (columnAtReal x) ∈ U ∧
        ∀ i, columnGramTriple q x (f i) = columnGramTriple q u v ∧
          k (columnAtFinite (f i)) ∈ K ∧ ((2:ℝ)^n)⁻¹ • g (columnAtReal (f i)) ∈ U

private theorem scale_shear {D : Type} [Ring D] [Algebra ℝ D] (x y : D × D) (z : D)
    (r : ℝ) (hr : 0 < r) (i : ℕ) :
    r⁻¹ • (y + columnRight x (i • z)) =
      r⁻¹ • y + columnRight (r • x) (((i:ℝ) / (r*r)) • z) := by
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1
  ext <;> simp only [columnRight,Prod.smul_fst,Prod.smul_snd,smul_mul_assoc,
    mul_smul_comm, ← mul_smul] <;> congr 1 <;> field_simp

theorem HasBinaryReduction.many {σ : AlgebraInvolution ℚ B}
    (h : IsHermitianColumnPair σ q) {z : B} (hz : σ z = -z) (hnz : z ≠ 0)
    {u v : B × B} (hr : HasBinaryReduction q p w b u v) : HasBinaryMultiplicity q p w b u v := by
  obtain ⟨U,K,hU,hK,hr⟩ := hr
  let T := Icc (0 : ℝ) 2
  let V := (fun d : ℝ × X => d.1 • d.2) '' (T ×ˢ U)
  have hv : IsCompact V := (isCompact_Icc.prod hU).image (continuous_fst.smul continuous_snd)
  let e := (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
  let l := (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  obtain ⟨W,hW,hVW,hw⟩ := bounded_shears (e z) hv (show IsCompact T from isCompact_Icc)
  obtain ⟨J,hJ,hKJ,hj⟩ := bounded_shears (l z) hK (isCompact_integralFiniteAdeles ℚ)
  refine ⟨W,J,hW,hJ,?_⟩
  intro g k hm he hg hk
  obtain ⟨s,x,y,hs,hs',hxy,hx,hy,hxr,hyr⟩ := hr g k hm he hg hk
  obtain ⟨n,hn,hl,hu⟩ := round_scale hs
  have hn' := hs'.imp hn id
  let r := (2:ℝ)^n
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hrp : 0 < r := zero_lt_one.trans_le hr1
  have hsp : 0 < s := zero_lt_one.trans_le hs
  have hxv : r • g (columnAtReal x) ∈ V := by
    refine ⟨(r / s,s • g (columnAtReal x)),⟨hl,hxr⟩,?_⟩
    dsimp only
    rw [← mul_smul,div_mul_cancel₀ _ hsp.ne']
  have hyv : r⁻¹ • g (columnAtReal y) ∈ V := by
    refine ⟨(s / r,s⁻¹ • g (columnAtReal y)),⟨hu,hyr⟩,?_⟩
    dsimp only
    rw [← mul_smul,show s/r*s⁻¹ = r⁻¹ by field_simp]
  obtain ⟨hi,hi'⟩ := many_shears h hz hnz hn' hxy
  refine ⟨n,x,fun i => y + columnRight x (i.val • z),hn',hi,hKJ hx,hVW hxv,?_⟩
  intro i
  refine ⟨hi' i,?_,?_⟩
  · have hf : columnAtFinite (y + columnRight x (i.val • z)) = columnAtFinite y +
        columnRight (columnAtFinite x) (l (i.val • z)) := by
      ext <;> simp [columnAtFinite,columnRight,l,TensorProduct.tmul_add,
        Algebra.TensorProduct.tmul_mul_tmul]
    rw [hf,map_add,hk,map_nsmul,← Nat.cast_smul_eq_nsmul Af]
    exact hj _ hx _ hy _ (show (i.val : Af) ∈ integralFiniteAdeles ℚ by simp)
  · have hf : columnAtReal (y + columnRight x (i.val • z)) = columnAtReal y +
        columnRight (columnAtReal x) (e (i.val • z)) := by
      ext <;> simp [columnAtReal,columnRight,e,TensorProduct.tmul_add,
        Algebra.TensorProduct.tmul_mul_tmul]
    rw [hf,map_add,hg,map_nsmul,scale_shear _ _ _ r hrp]
    apply hw _ hxv _ hyv
    have hil : (i.val:ℝ) < r := by unfold r; exact_mod_cast i.isLt
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    nlinarith

end Langlands.Global.WeilSiegel

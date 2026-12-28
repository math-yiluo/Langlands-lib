import Langlands.Stabilization.Ordinary.Spectral.KernelPairs
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-! # Pure kernels restricted to the height subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 180000

open Finset Langlands.TraceFormula.Ordinary
open scoped Classical CompactlySupported Pointwise

namespace Langlands.Stabilization.Ordinary.Spectral.KernelAlgebra

variable {V : Type*} [Fintype V] {G : V → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  {J : V → Type*} (k : ∀ v, J v → C_c(G v, ℂ))
  {X : Type*} [Group X] [TopologicalSpace X] (p : X →* ∀ v, G v)
  (K : (∀ v, J v) → C_c(X, ℂ))

/-- Restriction of an elementary product to the subgroup parametrized by `p`. -/
def Products : Prop := ∀ j x, K j x = ∏ v, k v (j v) (p x v)

variable {k p K} (h : Products k p K)

include h in
theorem product_span (f : ∀ v, C_c(G v, ℂ))
    (hf : ∀ v, f v ∈ Submodule.span ℂ (Set.range (k v))) :
    ∃ b ∈ Submodule.span ℂ (Set.range K), ∀ x, b x = ∏ v, f v (p x v) := by
  let T (v : V) : C_c(G v, ℂ) →ₗ[ℂ] (X → ℂ) :=
    ⟨⟨fun a x => a (p x v),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let R : C_c(X, ℂ) →ₗ[ℂ] (X → ℂ) := ⟨⟨fun b => b,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let S := fun v => T v '' (Set.range (k v))
  have hp (s : Finset V) : ∏ v ∈ s, T v (f v) ∈ ∏ v ∈ s, Submodule.span ℂ (S v) := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty, prod_empty]; exact Submodule.one_le.mp le_rfl
    | @insert v s hv ih =>
      rw [prod_insert hv, prod_insert hv]
      apply Submodule.mul_mem_mul _ ih
      unfold S
      rw [← Submodule.map_span]
      exact ⟨_,hf v,rfl⟩
  have hsub : (∏ v, S v) ⊆ R '' (Set.range K) := by
    intro a ha
    obtain ⟨g,hg,rfl⟩ := (Set.mem_fintype_prod S a).mp ha
    have hv (v : V) : ∃ j, T v (k v j) = g v := by
      obtain ⟨_,⟨j,rfl⟩,he⟩ := hg v
      exact ⟨j,he⟩
    choose j hj using hv
    refine ⟨K j,⟨j,rfl⟩,funext fun x => ?_⟩
    rw [prod_apply]
    exact (h j x).trans (prod_congr rfl fun v _ => congrFun (hj v) x)
  have hu := hp univ
  rw [Submodule.prod_span] at hu
  have hm := (Submodule.span_mono (R := ℂ) hsub) hu
  rw [← Submodule.map_span] at hm
  obtain ⟨b,hb,he⟩ := hm
  refine ⟨b,hb,fun x => ?_⟩
  have hx := congrFun he x
  rw [prod_apply] at hx
  exact hx

variable (A : ∀ v, KernelAlgebra (k v)) (ht : ∀ v, Translated (k v))

omit [Fintype V] in
include A ht in
private theorem supported (v : V) (x : G v) :
    ∃ f ∈ Submodule.span ℂ (Set.range (k v)), f x ≠ 0 := by
  obtain ⟨f,hf,h₁⟩ := (A v).at_one
  by_contra! hn
  apply h₁
  clear h₁
  induction hf using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨g,hg,he⟩ := ht v x j
    simpa only [mul_one, hn g hg] using (he 1).symm
  | zero => rfl
  | add _ _ _ _ h₁ h₂ => simp [h₁,h₂]
  | smul _ _ _ h₁ => simp [h₁]

include h ht in
theorem translated_products : Translated K := by
  intro x j
  choose f hf he using fun v => ht v (p x v) (j v)
  obtain ⟨b,hb,hb'⟩ := product_span h f hf
  refine ⟨b,hb,fun y => ?_⟩
  rw [hb', map_mul, h]
  exact prod_congr rfl fun v _ => he v _

include h A ht in
theorem algebra_products (hi : Function.Injective p) : KernelAlgebra K where
  at_one := by
    choose f hf hn using fun v => supported A ht v (p 1 v)
    obtain ⟨b,hb,he⟩ := product_span h f hf
    exact ⟨b,hb,by rw [he]; exact prod_ne_zero_iff.mpr fun v _ => hn v⟩
  separate x y hxy := by
    obtain ⟨w,hw⟩ := Function.ne_iff.mp (hi.ne hxy)
    choose f hf hn using fun v => supported A ht v (p x v)
    obtain ⟨b,hb,he⟩ := product_span h f hf
    have bx : b x ≠ 0 := by rw [he]; exact prod_ne_zero_iff.mpr fun v _ => hn v
    by_cases hbxy : b x = b y
    · obtain ⟨a,ha,ha'⟩ := (A w).separate _ _ hw
      let g := Function.update f w (a * f w)
      have hg (v) : g v ∈ Submodule.span ℂ (Set.range (k v)) := by
        by_cases hv : v = w
        · subst v
          rw [show g w = _ from Function.update_self _ _ _]
          exact (A w).mul _ ha _ (hf w)
        · simpa only [g, Function.update_of_ne hv] using hf v
      obtain ⟨c,hc,hc'⟩ := product_span h g hg
      have ev (z) : c z = a (p z w) * b z := by
        rw [hc', he, ← mul_prod_erase _ _ (mem_univ w), ← mul_prod_erase _ (fun v => f v (p z v)) (mem_univ w)]
        simp only [g, Function.update_self, CompactlySupportedContinuousMap.mul_apply, mul_assoc]
        congr 2
        exact prod_congr rfl fun v hv => by rw [Function.update_of_ne (mem_erase.mp hv).1]
      exact ⟨c,hc,by rw [ev,ev,← hbxy]; exact fun e => ha' (mul_right_cancel₀ bx e)⟩
    · exact ⟨b,hb,hbxy⟩
  mul f hf g hg := by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨i,rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem _ hg =>
        obtain ⟨j,rfl⟩ := hg
        obtain ⟨b,hb,he⟩ := product_span h (fun v => k v (i v) * k v (j v)) (fun v =>
          (A v).mul _ (Submodule.subset_span (Set.mem_range_self _)) _
            (Submodule.subset_span (Set.mem_range_self _)))
        have eq : K i * K j = b := by
          ext x
          simp only [CompactlySupportedContinuousMap.mul_apply, h i x, h j x, he, prod_mul_distrib]
        exact eq.symm ▸ hb
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul _ _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h₁
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h₁
  conj f hf := by
    induction hf using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨i,rfl⟩ := hf
      obtain ⟨b,hb,he⟩ := product_span h (fun v => star (k v (i v))) (fun v =>
        (A v).conj _ (Submodule.subset_span (Set.mem_range_self _)))
      have eq : star (K i) = b := by
        ext x
        simp only [CompactlySupportedContinuousMap.star_apply, h i x, he, star_prod]
      exact eq.symm ▸ hb
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [star_add]; exact Submodule.add_mem _ h₁ h₂
    | smul _ _ _ h₁ => rw [star_smul]; exact Submodule.smul_mem _ _ h₁

section Level

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

/-- The actual local height subgroup is a subgroup of the product of the
point groups. The tests are required to be level kernels, including the
finite-rank and central lifting properties. -/
theorem level {F : Type} [Field F] [NumberField F] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] [LocallyOfFiniteType B.X.hom] {D : CentralDatum F B}
    {L : D.Level} {m : L.Measures} {I : ↥L.V → Type*}
    (k : ∀ v, I v → C_c(PlaceGroupPoints F B v.val, ℂ))
    (K : (∀ v, I v) → LevelKernel m)
    (hp : ∀ j (x : L.Domain), (K j).kernel x = ∏ v, k v (j v) (x.val v))
    (ha : ∀ v, KernelAlgebra (k v)) (ht : ∀ v, Translated (k v)) :
    KernelAlgebra (fun j => (K j).kernel) ∧ Translated (fun j => (K j).kernel) := by
  have h : Products k (CentralFibre.localDomain L.V D.Z).subtype (fun j => (K j).kernel) := hp
  exact ⟨algebra_products h ha ht Subtype.val_injective, translated_products h ht⟩

end Level

end Langlands.Stabilization.Ordinary.Spectral.KernelAlgebra

#check Langlands.Stabilization.Ordinary.Spectral.KernelAlgebra.Products

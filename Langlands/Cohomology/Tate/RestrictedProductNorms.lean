import Langlands.Cohomology.RestrictedProduct
import Langlands.Cohomology.Tate.ZeroProof
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Coinduced

/-! # Invariant tensors of a restricted product modulo norms -/

noncomputable section

universe u v

open CategoryTheory
open scoped MonoidalCategory

namespace Langlands.Tate.RestrictedNorms

set_option autoImplicit false

section Expansion

variable (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] [Module.Free R X]

/-- The index type of the chosen basis of a free module. -/
abbrev Idx := Module.Free.ChooseBasisIndex R X

/-- The chosen basis of a free module. -/
abbrev basisX : Module.Basis (Idx R X) R X := Module.Free.chooseBasis R X

variable [Module.Finite R X]

/-- Expansion of a tensor in the chosen basis of a finite free module. -/
def expand (A : Type u) [AddCommGroup A] [Module R A] : TensorProduct R A X ≃ₗ[R] (Idx R X → A) :=
  (TensorProduct.equivFinsuppOfBasisRight (basisX R X)).trans
    (Finsupp.linearEquivFunOnFinite R A (Idx R X))

variable {R X}

theorem expand_map {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) (s : TensorProduct R A X) (k : Idx R X) :
    expand R X B (TensorProduct.map f LinearMap.id s) k = f (expand R X A s k) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    simp only [expand, LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
      TensorProduct.map_tmul, LinearMap.id_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    exact (f.map_smul _ _).symm
  | add s s' hs hs' => simp only [map_add, Pi.add_apply, hs, hs']

theorem expand_ext {A : Type u} [AddCommGroup A] [Module R A] {s s' : TensorProduct R A X}
    (h : ∀ k, expand R X A s k = expand R X A s' k) : s = s' :=
  (expand R X A).injective (funext h)

/-- A tensor with a free finite module is zero if all its images under a jointly injective family
of linear maps are zero. -/
theorem tensor_eq_zero_of_components {ι : Type v} {A : Type u} {B : ι → Type u} [AddCommGroup A]
    [Module R A] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (f : ∀ i, A →ₗ[R] B i)
    (hf : ∀ a, (∀ i, f i a = 0) → a = 0) (s : TensorProduct R A X)
    (hs : ∀ i, TensorProduct.map (f i) (LinearMap.id : X →ₗ[R] X) s = 0) : s = 0 := by
  apply expand_ext
  intro k
  rw [map_zero, Pi.zero_apply]
  apply hf
  intro i
  have h := congrArg (fun t => expand R X (B i) t k) (hs i)
  simpa only [expand_map, map_zero, Pi.zero_apply] using h

/-- Tensoring with a free finite module preserves injectivity. -/
theorem tensor_map_injective {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (f : A →ₗ[R] B) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f (LinearMap.id : X →ₗ[R] X)) := by
  intro s s' h
  apply expand_ext
  intro k
  apply hf
  rw [← expand_map, ← expand_map, h]

/-- A family of tensors whose basis coordinates are simultaneously realized by elements of `A`
is realized by a tensor of `A`. -/
theorem tensor_exists_components {ι : Type v} {A : Type u} {B : ι → Type u} [AddCommGroup A]
    [Module R A] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (f : ∀ i, A →ₗ[R] B i)
    (q : ∀ i, TensorProduct R (B i) X)
    (h : ∀ k, ∃ a, ∀ i, f i a = expand R X (B i) (q i) k) :
    ∃ s : TensorProduct R A X, ∀ i, TensorProduct.map (f i) LinearMap.id s = q i := by
  choose a ha using h
  refine ⟨(expand R X A).symm a, fun i => expand_ext fun k => ?_⟩
  rw [expand_map, LinearEquiv.apply_symm_apply, ha]

/-- If the basis coordinates of `f ⊗ 1 (s)` lie in the range of `j`, so does `f ⊗ 1 (s)`. -/
theorem tensor_mem_range {A B U : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup U] [Module R U] (f : A →ₗ[R] B) (j : U →ₗ[R] B)
    (s : TensorProduct R A X) (h : ∀ k, f (expand R X A s k) ∈ Set.range j) :
    ∃ y : TensorProduct R U X, TensorProduct.map j LinearMap.id y =
      TensorProduct.map f LinearMap.id s := by
  choose c hc using h
  refine ⟨(expand R X U).symm c, expand_ext fun k => ?_⟩
  rw [expand_map, expand_map, LinearEquiv.apply_symm_apply, hc]

end Expansion

section Equivariance

variable {k G : Type u} [CommRing k] [Group G]

/-- The tensor of a morphism of representations with the identity, on underlying modules. -/
abbrev tensorMap {A B : Rep.{u} k G} (X : Rep.{u} k G) (f : A ⟶ B) :
    (A ⊗ X : Rep k G) →ₗ[k] (B ⊗ X : Rep k G) :=
  TensorProduct.map f.hom.toLinearMap (LinearMap.id : X →ₗ[k] X)

theorem tensorMap_comm {A B : Rep.{u} k G} (X : Rep.{u} k G) (f : A ⟶ B) (g : G)
    (s : (A ⊗ X : Rep k G)) :
    tensorMap X f ((A ⊗ X : Rep k G).ρ g s) = (B ⊗ X : Rep k G).ρ g (tensorMap X f s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change TensorProduct.map f.hom.toLinearMap LinearMap.id
        (TensorProduct.map (A.ρ g) (X.ρ g) (TensorProduct.tmul k a x)) =
      TensorProduct.map (B.ρ g) (X.ρ g)
        (TensorProduct.map f.hom.toLinearMap LinearMap.id (TensorProduct.tmul k a x))
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Rep.hom_comm_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs']

theorem tensorMap_norm [Fintype G] {A B : Rep.{u} k G} (X : Rep.{u} k G) (f : A ⟶ B)
    (s : (A ⊗ X : Rep k G)) :
    tensorMap X f ((A ⊗ X : Rep k G).ρ.norm s) = (B ⊗ X : Rep k G).ρ.norm (tensorMap X f s) := by
  simp only [Representation.norm, LinearMap.sum_apply, map_sum, tensorMap_comm]

end Equivariance

section Blocks

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]
  {I : Type v} {A : Rep.{u} k G} {P U : I → Rep.{u} k G}
  {π : ∀ i, A ⟶ P i} {j : ∀ i, U i ⟶ P i}

/-- **Invariant tensors of a restricted product modulo norms.** Let `A` be the restricted product
of the `P i` with respect to the `U i`, with sections `σ i` of the components that are orthogonal
to the other components, and let `X` be finite free. If the invariants of `U i ⊗ X` are norms for
all but finitely many `i`, every invariant `t` of `A ⊗ X` is, modulo norms, the sum of its block
parts `(σ i ∘ π i ⊗ 1) t` over finitely many `i`. -/
theorem exists_sum_blocks (h : Cohomology.IsRestrictedProduct π j) (σ : ∀ i, P i ⟶ A)
    (hσ : ∀ i p, (π i).hom ((σ i).hom p) = p)
    (hσ' : ∀ i i', i ≠ i' → ∀ p, (π i').hom ((σ i).hom p) = 0)
    (X : Rep.{u} k G) [Module.Free k X] [Module.Finite k X]
    (hU : {i | ∃ y : (U i ⊗ X : Rep k G).ρ.invariants, y ∉ normImage (U i ⊗ X)}.Finite)
    (t : (A ⊗ X : Rep k G).ρ.invariants) :
    ∃ (S : Finset I) (n : (A ⊗ X : Rep k G)),
      t.1 = ∑ i ∈ S, tensorMap X (π i ≫ σ i) t.1 + (A ⊗ X : Rep k G).ρ.norm n := by
  classical
  let tk : Idx k X → A := expand k X A t.1
  have hS₁ : {i | ∃ κ, (π i).hom (tk κ) ∉ Set.range (j i).hom}.Finite := by
    have hset : {i | ∃ κ, (π i).hom (tk κ) ∉ Set.range (j i).hom} =
        ⋃ κ, {i | (π i).hom (tk κ) ∉ Set.range (j i).hom} := by
      ext i
      simp
    rw [hset]
    exact Set.finite_iUnion fun κ => h.finite (tk κ)
  let S : Finset I := (hS₁.union hU).toFinset
  have hmemS : ∀ i, i ∉ S → (∀ κ, (π i).hom (tk κ) ∈ Set.range (j i).hom) ∧
      ∀ y : (U i ⊗ X : Rep k G).ρ.invariants, y ∈ normImage (U i ⊗ X) := by
    intro i hi
    simp only [S, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
      not_exists, not_not] at hi
    exact hi
  -- the components outside `S` are norms of integral tensors
  have hy : ∀ i, i ∉ S → ∃ n : (U i ⊗ X : Rep k G),
      tensorMap X (j i) ((U i ⊗ X : Rep k G).ρ.norm n) = tensorMap X (π i) t.1 := by
    intro i hi
    obtain ⟨hcoord, hnorm⟩ := hmemS i hi
    obtain ⟨y, hy⟩ := tensor_mem_range (π i).hom.toLinearMap (j i).hom.toLinearMap t.1 hcoord
    have hinv : ∀ g, (U i ⊗ X : Rep k G).ρ g y = y := by
      intro g
      apply tensor_map_injective (j i).hom.toLinearMap (h.injective i)
      change tensorMap X (j i) _ = tensorMap X (j i) y
      rw [tensorMap_comm]
      rw [show tensorMap X (j i) y = tensorMap X (π i) t.1 from hy, ← tensorMap_comm, t.2 g]
    obtain ⟨n, hn⟩ := hnorm ⟨y, hinv⟩
    refine ⟨n, ?_⟩
    have hn' : (U i ⊗ X : Rep k G).ρ.norm n = y := congrArg Subtype.val hn
    rw [hn']
    exact hy
  choose! m hm using hy
  -- glue the integral tensors
  let q : ∀ i, (P i ⊗ X : Rep k G) := fun i => if i ∈ S then 0 else tensorMap X (j i) (m i)
  obtain ⟨n, hn⟩ := tensor_exists_components (fun i => (π i).hom.toLinearMap) q (fun κ => by
    obtain ⟨a, ha⟩ := h.exists_eq (fun i => expand k X (P i) (q i) κ) (by
      refine Set.Finite.subset Set.finite_empty fun i hi => hi ?_
      by_cases hiS : i ∈ S
      · refine ⟨0, ?_⟩
        simp only [q, if_pos hiS, map_zero, Pi.zero_apply]
      · refine ⟨expand k X (U i) (m i) κ, ?_⟩
        simp only [q, if_neg hiS]
        rw [expand_map]
        rfl)
    exact ⟨a, ha⟩)
  refine ⟨S, n, ?_⟩
  rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
  apply tensor_eq_zero_of_components (fun i => (π i).hom.toLinearMap)
    (fun a ha => h.eq_zero a ha)
  intro i'
  change tensorMap X (π i') _ = 0
  have hblock : ∀ i (s : (A ⊗ X : Rep k G)), tensorMap X (π i') (tensorMap X (π i ≫ σ i) s) =
      if i = i' then tensorMap X (π i') s else 0 := by
    intro i s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      change TensorProduct.tmul k ((π i').hom ((σ i).hom ((π i).hom a))) x = _
      split_ifs with hii
      · subst hii
        rw [hσ]
        rfl
      · rw [hσ' i i' hii, TensorProduct.zero_tmul]
    | add s s' hs hs' => simp only [map_add, hs, hs']; split_ifs <;> simp
  rw [map_sub, map_sub, map_sum, tensorMap_norm]
  simp only [hblock, Finset.sum_ite_eq', hn]
  by_cases hi' : i' ∈ S
  · simp only [if_pos hi', q, sub_self, map_zero]
  · simp only [if_neg hi', q, sub_zero]
    rw [← tensorMap_norm, hm i' hi', sub_self]

end Blocks

section Coinduced

variable {k G H : Type u} [CommRing k] [Group G] [Group H] (φ : H →* G)
  (hφ : Function.Injective φ) (M : Rep.{u} k H)

open scoped Classical in
/-- The function on `G` supported on `φ(H)` with value `h • u` at `φ h`. -/
def extendFun (u : M) (g : G) : M :=
  if hg : ∃ h, φ h = g then M.ρ hg.choose u else 0

include hφ in
theorem extendFun_map (u : M) (h : H) : extendFun φ M u (φ h) = M.ρ h u := by
  have hex : ∃ h', φ h' = φ h := ⟨h, rfl⟩
  rw [extendFun, dif_pos hex, hφ hex.choose_spec]

theorem extendFun_of_not_mem (u : M) {g : G} (hg : g ∉ Set.range φ) : extendFun φ M u g = 0 := by
  rw [extendFun, dif_neg (fun ⟨h, hh⟩ => hg ⟨h, hh⟩)]

include hφ in
theorem extendFun_mem (u : M) : extendFun φ M u ∈ Representation.coindV φ M.ρ := by
  intro h g
  by_cases hg : g ∈ Set.range φ
  · obtain ⟨h', rfl⟩ := hg
    rw [← map_mul, extendFun_map φ hφ, extendFun_map φ hφ, map_mul, Module.End.mul_apply]
  · have hg' : φ h * g ∉ Set.range φ := by
      rintro ⟨h'', hh''⟩
      exact hg ⟨h⁻¹ * h'', by rw [map_mul, hh'', map_inv, inv_mul_cancel_left]⟩
    rw [extendFun_of_not_mem φ M u hg, extendFun_of_not_mem φ M u hg', map_zero]

/-- The extension by zero `M → Coind_φ M`, `u ↦ (φ h ↦ h • u)`, as a linear map. -/
def extend : M →ₗ[k] (Rep.coind φ M) where
  toFun u := ⟨extendFun φ M u, extendFun_mem φ hφ M u⟩
  map_add' u u' := Subtype.ext (funext fun g => by
    change extendFun φ M (u + u') g = extendFun φ M u g + extendFun φ M u' g
    unfold extendFun
    split_ifs <;> simp)
  map_smul' c u := Subtype.ext (funext fun g => by
    change extendFun φ M (c • u) g = c • extendFun φ M u g
    unfold extendFun
    split_ifs <;> simp)

/-- The evaluation of a coinduced function at `g`, as a linear map. -/
def evalAt (g : G) : (Rep.coind φ M) →ₗ[k] M where
  toFun f := f.1 g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (X : Rep.{u} k G) [Module.Free k X] [Module.Finite k X]

omit [Module.Free k X] [Module.Finite k X] in
theorem evalAt_tensor (g : G) (s : (Rep.coind φ M ⊗ X : Rep k G)) :
    TensorProduct.map (evalAt φ M g) (LinearMap.id : X →ₗ[k] X) s =
      TensorProduct.map (LinearMap.id : M →ₗ[k] M) (X.ρ g⁻¹)
        (TensorProduct.map (evalAt φ M 1) LinearMap.id ((Rep.coind φ M ⊗ X : Rep k G).ρ g s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    change TensorProduct.tmul k (f.1 g) x = TensorProduct.map LinearMap.id (X.ρ g⁻¹)
      (TensorProduct.map (evalAt φ M 1) LinearMap.id
        (TensorProduct.map ((Rep.coind φ M).ρ g) (X.ρ g) (TensorProduct.tmul k f x)))
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    have hx : X.ρ g⁻¹ (X.ρ g x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [hx]
    change TensorProduct.tmul k (f.1 g) x = TensorProduct.tmul k (f.1 (1 * g)) x
    rw [one_mul]
  | add s s' hs hs' => simp only [map_add, hs, hs']

/-- Two invariant tensors of `Coind_φ M ⊗ X` with the same value at `1` are equal. -/
theorem coind_tensor_ext [Fintype G] {s s' : (Rep.coind φ M ⊗ X : Rep k G)}
    (hs : ∀ g, (Rep.coind φ M ⊗ X : Rep k G).ρ g s = s)
    (hs' : ∀ g, (Rep.coind φ M ⊗ X : Rep k G).ρ g s' = s')
    (h : TensorProduct.map (evalAt φ M 1) (LinearMap.id : X →ₗ[k] X) s =
      TensorProduct.map (evalAt φ M 1) LinearMap.id s') : s = s' := by
  rw [← sub_eq_zero]
  apply tensor_eq_zero_of_components (fun g : G => evalAt φ M g)
    (fun f hf => Subtype.ext (funext fun g => hf g))
  intro g
  rw [map_sub, sub_eq_zero, evalAt_tensor φ M X g s, evalAt_tensor φ M X g s', hs, hs', h]

omit [Module.Free k X] [Module.Finite k X] in
open scoped Classical in
theorem evalAt_one_extend_tensor (m : (M ⊗ Rep.res φ X : Rep k H)) (g : G) :
    TensorProduct.map (evalAt φ M 1) (LinearMap.id : X →ₗ[k] X)
        ((Rep.coind φ M ⊗ X : Rep k G).ρ g (TensorProduct.map (extend φ hφ M) LinearMap.id m)) =
      if hg : ∃ h, φ h = g then (M ⊗ Rep.res φ X : Rep k H).ρ hg.choose m else 0 := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul u x =>
    change TensorProduct.map (evalAt φ M 1) LinearMap.id
        (TensorProduct.map ((Rep.coind φ M).ρ g) (X.ρ g)
          (TensorProduct.map (extend φ hφ M) LinearMap.id (TensorProduct.tmul k u x))) = _
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    change TensorProduct.tmul k (extendFun φ M u (1 * g)) (X.ρ g x) = _
    rw [one_mul]
    split_ifs with hg
    · have hc : φ hg.choose = g := hg.choose_spec
      rw [show extendFun φ M u g = M.ρ hg.choose u by rw [← extendFun_map φ hφ M u hg.choose, hc]]
      change _ = TensorProduct.map (M.ρ hg.choose) (X.ρ (φ hg.choose)) (TensorProduct.tmul k u x)
      rw [TensorProduct.map_tmul, hc]
    · rw [extendFun_of_not_mem φ M u (fun ⟨h, hh⟩ => hg ⟨h, hh⟩), TensorProduct.zero_tmul]
  | add s s' hs hs' =>
    simp only [map_add, hs, hs']
    split_ifs <;> simp

include hφ in
/-- **Shapiro's lemma for norms.** If the invariants of `M ⊗ Res X` are norms, so are the
invariants of `Coind_φ M ⊗ X`. -/
theorem coind_tensor_mem_normImage [Fintype G] [Fintype H]
    (hM : ∀ y : (M ⊗ Rep.res φ X : Rep k H).ρ.invariants, y ∈ normImage (M ⊗ Rep.res φ X))
    (y : (Rep.coind φ M ⊗ X : Rep k G).ρ.invariants) :
    y ∈ normImage (Rep.coind φ M ⊗ X) := by
  classical
  -- the value at `1` is an invariant of `M ⊗ Res X`
  let y₁ : (M ⊗ Rep.res φ X : Rep k H) :=
    TensorProduct.map (evalAt φ M 1) (LinearMap.id : X →ₗ[k] X) y.1
  have hy₁ : ∀ h, (M ⊗ Rep.res φ X : Rep k H).ρ h y₁ = y₁ := by
    intro h
    have key : ∀ s : (Rep.coind φ M ⊗ X : Rep k G),
        (M ⊗ Rep.res φ X : Rep k H).ρ h (TensorProduct.map (evalAt φ M 1) LinearMap.id s) =
          TensorProduct.map (evalAt φ M 1) LinearMap.id ((Rep.coind φ M ⊗ X : Rep k G).ρ (φ h) s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul f x =>
        change TensorProduct.map (M.ρ h) (X.ρ (φ h))
            (TensorProduct.tmul k (f.1 1) x) =
          TensorProduct.tmul k (f.1 (1 * φ h)) (X.ρ (φ h) x)
        rw [TensorProduct.map_tmul, one_mul]
        have hf := f.2 h 1
        rw [mul_one] at hf
        rw [hf]
      | add s s' hs hs' => simp only [map_add, hs, hs']
    change (M ⊗ Rep.res φ X : Rep k H).ρ h (TensorProduct.map (evalAt φ M 1) LinearMap.id y.1) = y₁
    rw [key, y.2 (φ h)]
  obtain ⟨m, hm⟩ := hM ⟨y₁, hy₁⟩
  have hm' : (M ⊗ Rep.res φ X : Rep k H).ρ.norm m = y₁ := congrArg Subtype.val hm
  refine ⟨TensorProduct.map (extend φ hφ M) LinearMap.id m, Subtype.ext ?_⟩
  change (Rep.coind φ M ⊗ X : Rep k G).ρ.norm (TensorProduct.map (extend φ hφ M) LinearMap.id m) = y.1
  apply coind_tensor_ext φ M X ((Rep.coind φ M ⊗ X : Rep k G).ρ.self_norm_apply · _) y.2
  change _ = y₁
  rw [← hm']
  simp only [Representation.norm, LinearMap.sum_apply, map_sum]
  refine (Fintype.sum_of_injective φ hφ _ _ (fun g hg => ?_) (fun h => ?_)).symm
  · rw [evalAt_one_extend_tensor φ hφ M X m g, dif_neg (fun ⟨h, hh⟩ => hg ⟨h, hh⟩)]
  · have hex : ∃ h', φ h' = φ h := ⟨h, rfl⟩
    rw [evalAt_one_extend_tensor φ hφ M X m (φ h), dif_pos hex, hφ hex.choose_spec]

end Coinduced

end Langlands.Tate.RestrictedNorms

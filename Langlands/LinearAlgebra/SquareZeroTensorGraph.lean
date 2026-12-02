import Langlands.LinearAlgebra.SquareZeroSubmoduleGraph
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Graph coordinates for scalar extensions by split square-zero rings -/

noncomputable section

open scoped Pointwise TensorProduct

namespace Langlands.LinearAlgebra.SquareZeroTensorGraph

variable {k I P Q V : Type*} [CommRing k]
  [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
  [AddCommGroup V] [Module k V]

local notation "R" => TrivSqZeroExt k I
local notation "K" => TrivSqZeroExt.kerIdeal k I

/-- The reduction of a constant module over the split square-zero ring. -/
def reduce : R ⊗[k] V →ₗ[k] V :=
  (TensorProduct.lid k V).toLinearMap.comp
    (TensorProduct.map (TrivSqZeroExt.fstHom k k I).toLinearMap LinearMap.id)

/-- Insert an ideal-valued tensor into the scalar extension. -/
def idealTensor : I ⊗[k] V →ₗ[k] R ⊗[k] V :=
  TensorProduct.map (TrivSqZeroExt.inrHom k I) LinearMap.id

/-- Project to the coefficient tensor of a constant module. -/
def coefficients : R ⊗[k] V →ₗ[k] I ⊗[k] V :=
  TensorProduct.map (TrivSqZeroExt.sndHom k I) LinearMap.id

@[simp] theorem reduce_tmul (r : R) (v : V) : reduce (r ⊗ₜ v) = r.fst • v := by
  simp [reduce]

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
@[simp] theorem idealTensor_tmul (i : I) (v : V) :
    idealTensor (k := k) (i ⊗ₜ v) = TrivSqZeroExt.inr i ⊗ₜ v := rfl

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
@[simp] theorem coefficients_tmul (r : R) (v : V) : coefficients (r ⊗ₜ v) = r.snd ⊗ₜ v := rfl

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
@[simp] theorem coefficients_idealTensor (z : I ⊗[k] V) : coefficients (idealTensor z) = z := by
  have h : (coefficients (k := k) (I := I) (V := V)).comp idealTensor = LinearMap.id := by
    apply TensorProduct.ext'
    intro i v
    simp
  exact LinearMap.congr_fun h z

@[simp] theorem reduce_idealTensor (z : I ⊗[k] V) : reduce (idealTensor z) = 0 := by
  have h : (reduce (k := k) (I := I) (V := V)).comp idealTensor = 0 := by
    apply TensorProduct.ext'
    intro i v
    simp
  exact LinearMap.congr_fun h z

/-- Every tensor is the sum of its constant part and its ideal-valued part. -/
theorem tensor_eq_reduce_add_idealTensor (z : R ⊗[k] V) :
    z = 1 ⊗ₜ reduce z + idealTensor (coefficients z) := by
  have h : LinearMap.id = (TensorProduct.mk k R V 1).comp reduce +
      (idealTensor (k := k) (I := I) (V := V)).comp coefficients := by
    apply TensorProduct.ext'
    intro r v
    change r ⊗ₜ[k] v = (1 : R) ⊗ₜ[k] (r.fst • v) + TrivSqZeroExt.inr r.snd ⊗ₜ[k] v
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    rw [← Algebra.algebraMap_eq_smul_one, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_fst_add_inr_snd_eq]
  exact LinearMap.congr_fun h z

theorem reduce_smul (r : R) (z : R ⊗[k] V) : reduce (r • z) = r.fst • reduce z := by
  induction z using TensorProduct.inductionOn with
  | tmul s v => simp [TensorProduct.smul_tmul', smul_eq_mul, mul_smul]
  | add z w hz hw => simp [smul_add, hz, hw]

theorem idealTensor_smul (r : R) (z : I ⊗[k] V) :
    r • idealTensor z = idealTensor (r.fst • z) := by
  induction z using TensorProduct.inductionOn with
  | tmul i v =>
    rw [idealTensor_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', idealTensor_tmul]
    congr 1
    change r * TrivSqZeroExt.inr i = TrivSqZeroExt.inr (r.fst • i)
    nth_rw 1 [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
    simp [add_mul, TrivSqZeroExt.inl_mul_inr]
  | add z w hz hw => simp [smul_add, hz, hw]

theorem idealTensor_mem (z : I ⊗[k] V) : idealTensor z ∈ K • (⊤ : Submodule R (R ⊗[k] V)) := by
  induction z using TensorProduct.inductionOn with
  | tmul i v =>
    rw [idealTensor_tmul]
    have he : TrivSqZeroExt.inr i ⊗ₜ[k] v = (TrivSqZeroExt.inr i : R) • ((1 : R) ⊗ₜ[k] v) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    exact Submodule.smul_mem_smul ((TrivSqZeroExt.mem_kerIdeal_iff_inr k I _).2 rfl)
      Submodule.mem_top
  | add z w hz hw =>
    rw [map_add]
    exact Submodule.add_mem _ hz hw

/-- The ideal times the scalar extension is the kernel of reduction. -/
theorem mem_ideal_smul_iff (z : R ⊗[k] V) :
    z ∈ K • (⊤ : Submodule R (R ⊗[k] V)) ↔ reduce z = 0 := by
  constructor
  · intro hz
    let N : Submodule R (R ⊗[k] V) :=
      { carrier := {x | reduce x = 0}
        zero_mem' := map_zero _
        add_mem' := fun {x y} hx hy => by
          change reduce x = 0 at hx
          change reduce y = 0 at hy
          simp [hx, hy]
        smul_mem' := fun r {x} hx => by
          change reduce x = 0 at hx
          change reduce (r • x) = 0
          rw [reduce_smul, hx, smul_zero] }
    have hN : K • (⊤ : Submodule R (R ⊗[k] V)) ≤ N := by
      apply Submodule.smul_le.mpr
      intro r hr x _
      change reduce (r • x) = 0
      rw [reduce_smul, show r.fst = 0 from hr, zero_smul]
    exact hN hz
  · intro h
    have he := tensor_eq_reduce_add_idealTensor z
    rw [h, TensorProduct.tmul_zero, zero_add] at he
    rw [he]
    exact idealTensor_mem _

variable (I P Q)

/-- The reduced first-factor lifts in the product of the two constant modules. -/
abbrev Lifts := SquareZeroSubmoduleGraph.Lifts
  (P := R ⊗[k] P) (Q := R ⊗[k] Q) K

private theorem ideal_sq : K * K = ⊥ := by simpa only [pow_two] using TrivSqZeroExt.kerIdeal_sq k I

variable {I P Q}

/-- The scalar-linear extension of a coefficient-valued linear map into the ideal. -/
def extend (f : P →ₗ[k] I ⊗[k] Q) : R ⊗[k] P →ₗ[R] ↥(K • (⊤ : Submodule R (R ⊗[k] Q))) :=
  let g : R ⊗[k] P →ₗ[R] R ⊗[k] Q :=
    TensorProduct.AlgebraTensorModule.lift ((LinearMap.id : R →ₗ[R] R).smulRight
      ((idealTensor (k := k) (I := I)).comp f))
  g.codRestrict _ (fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      change r • idealTensor (f x) ∈ K • (⊤ : Submodule R (R ⊗[k] Q))
      exact Submodule.smul_mem _ r (idealTensor_mem (f x))
    | add z w hz hw =>
      rw [map_add]
      exact Submodule.add_mem _ hz hw)

@[simp] theorem extend_tmul (f : P →ₗ[k] I ⊗[k] Q) (r : R) (x : P) :
    ((extend f (r ⊗ₜ x)).1 : R ⊗[k] Q) = r • idealTensor (f x) := rfl

theorem extend_apply (f : P →ₗ[k] I ⊗[k] Q) (z : R ⊗[k] P) :
    ((extend f z).1 : R ⊗[k] Q) = idealTensor (f (reduce z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul r p => simp [idealTensor_smul]
  | add z w hz hw => simp [hz, hw]

/-- Restrict an ideal-valued map to constant elements and take its coefficients. -/
def restrict (f : R ⊗[k] P →ₗ[R] ↥(K • (⊤ : Submodule R (R ⊗[k] Q)))) :
    P →ₗ[k] I ⊗[k] Q :=
  coefficients.comp ((((Submodule.subtype _).comp f).restrictScalars k).comp
    (TensorProduct.mk k R P 1))

@[simp] theorem restrict_apply (f : R ⊗[k] P →ₗ[R] ↥(K • (⊤ : Submodule R (R ⊗[k] Q)))) (x : P) :
    restrict f x = coefficients (f (1 ⊗ₜ x)).1 := rfl

@[simp] theorem restrict_extend (f : P →ₗ[k] I ⊗[k] Q) : restrict (extend f) = f := by
  ext x
  simp

@[simp] theorem extend_restrict (f : R ⊗[k] P →ₗ[R] ↥(K • (⊤ : Submodule R (R ⊗[k] Q)))) :
    extend (restrict f) = f := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  apply Subtype.ext
  have h := tensor_eq_reduce_add_idealTensor (f ((1 : R) ⊗ₜ x)).1
  have hr := (mem_ideal_smul_iff _).1 (f ((1 : R) ⊗ₜ x)).2
  rw [hr, TensorProduct.tmul_zero, zero_add] at h
  rw [extend_tmul, restrict_apply, ← h, ← Submodule.coe_smul, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- A lifted summand in split coordinates is determined by the map on constant elements. -/
def equiv : Lifts (k := k) I P Q ≃ (P →ₗ[k] I ⊗[k] Q) :=
  (SquareZeroSubmoduleGraph.equiv K (ideal_sq I)).trans
    { toFun := restrict
      invFun := extend
      left_inv := extend_restrict
      right_inv := restrict_extend }

/-- The graph of the scalar-linear extension of a coefficient-valued linear map. -/
def lift (f : P →ₗ[k] I ⊗[k] Q) : Lifts (k := k) I P Q := equiv.symm f

@[simp] theorem mem_lift_iff (f : P →ₗ[k] I ⊗[k] Q) (x : (R ⊗[k] P) × (R ⊗[k] Q)) :
    x ∈ (lift f).1 ↔ x.2 = idealTensor (f (reduce x.1)) := by
  change x.2 = (extend f x.1).1 ↔ _
  rw [extend_apply]

variable {J : Type*} [AddCommGroup J] [Module k J] [Module kᵐᵒᵖ J] [IsCentralScalar k J]

local notation "S" => TrivSqZeroExt k J

/-- The map of constant modules induced by a linear map of square-zero coefficients. -/
def coefficientMap (φ : I →ₗ[k] J) : R ⊗[k] V →ₗ[k] S ⊗[k] V :=
  TensorProduct.map (TrivSqZeroExt.map φ).toLinearMap LinearMap.id

@[simp] theorem coefficientMap_tmul (φ : I →ₗ[k] J) (r : R) (v : V) :
    coefficientMap φ (r ⊗ₜ v) = TrivSqZeroExt.map φ r ⊗ₜ v := rfl

@[simp] theorem reduce_coefficientMap (φ : I →ₗ[k] J) (z : R ⊗[k] V) :
    reduce (coefficientMap φ z) = reduce z := by
  have h : reduce.comp (coefficientMap φ) = reduce (V := V) := by
    apply TensorProduct.ext'
    intro r v
    simp
  exact LinearMap.congr_fun h z

@[simp] theorem coefficientMap_idealTensor (φ : I →ₗ[k] J) (z : I ⊗[k] V) :
    coefficientMap φ (idealTensor z) = idealTensor (TensorProduct.map φ LinearMap.id z) := by
  have h : (coefficientMap φ (V := V)).comp idealTensor =
      idealTensor.comp (TensorProduct.map φ LinearMap.id) := by
    apply TensorProduct.ext'
    intro i v
    simp
  exact LinearMap.congr_fun h z

/-- Extending the scalars of a graph along a coefficient map applies that map to its
coefficient tensors. The extension is expressed as a span in the new constant module. -/
theorem span_coefficientMap_lift (φ : I →ₗ[k] J) (f : P →ₗ[k] I ⊗[k] Q) :
    Submodule.span S ((LinearMap.prodMap (coefficientMap φ (V := P)) (coefficientMap φ (V := Q))) ''
      ((lift f).1 : Set ((R ⊗[k] P) × (R ⊗[k] Q)))) =
        (lift ((TensorProduct.map φ LinearMap.id).comp f)).1 := by
  let F := (LinearMap.prodMap (coefficientMap φ (V := P)) (coefficientMap φ (V := Q)))
  let g := (TensorProduct.map φ (LinearMap.id : Q →ₗ[k] Q)).comp f
  let L : Submodule S ((S ⊗[k] P) × (S ⊗[k] Q)) := Submodule.span S (F '' (lift f).1)
  change L = (lift g).1
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ (lift f).1 at hx
    change F x ∈ (lift g).1
    rw [mem_lift_iff] at hx ⊢
    change coefficientMap φ x.2 = idealTensor (g (reduce (coefficientMap φ x.1)))
    simp [hx, g]
  · let G : S ⊗[k] P →ₗ[S] (S ⊗[k] P) × (S ⊗[k] Q) :=
      LinearMap.id.prod ((Submodule.subtype _).comp (extend g))
    have hG (x : P) : G ((1 : S) ⊗ₜ x) ∈ L := by
      apply Submodule.subset_span
      refine ⟨((1 : R) ⊗ₜ x, idealTensor (f x)), ?_, ?_⟩
      · change ((1 : R) ⊗ₜ x, idealTensor (f x)) ∈ (lift f).1
        rw [mem_lift_iff]
        simp
      · apply Prod.ext
        · change coefficientMap φ ((1 : R) ⊗ₜ x) = (1 : S) ⊗ₜ x
          simp
        · change coefficientMap φ (idealTensor (f x)) = (extend g ((1 : S) ⊗ₜ x)).1
          simp [g]
    have hG' (z : S ⊗[k] P) : G z ∈ L := by
      induction z using TensorProduct.inductionOn with
      | tmul s x =>
        have he : s ⊗ₜ[k] x = s • ((1 : S) ⊗ₜ[k] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [he, map_smul]
        exact Submodule.smul_mem _ _ (hG x)
      | add z w hz hw =>
        rw [map_add]
        exact Submodule.add_mem _ hz hw
    intro y hy
    have he : y = G y.1 := Prod.ext rfl ((mem_lift_iff g y).mp hy |>.trans
      (extend_apply g y.1).symm)
    rw [he]
    exact hG' y.1

end Langlands.LinearAlgebra.SquareZeroTensorGraph

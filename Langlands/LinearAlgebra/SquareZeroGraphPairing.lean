import Langlands.LinearAlgebra.SquareZeroTensorGraph
import Mathlib.LinearAlgebra.Contraction

/-! # The pairing on a graph over a split square-zero ring -/

noncomputable section

open scoped TensorProduct

namespace Langlands.LinearAlgebra.SquareZeroGraphPairing

open SquareZeroTensorGraph (reduce reduce_tmul idealTensor mem_lift_iff)

variable {k I P Q : Type*} [Field k]
  [AddCommGroup I] [Module k I]
  [AddCommGroup P] [Module k P] [Module.Finite k P]
  [AddCommGroup Q] [Module k Q]

/-- The coefficient-valued linear map obtained by pairing a coefficient tensor
in the second factor with the first factor. -/
def tensorPairing (b : Q ≃ₗ[k] Module.Dual k P) : I ⊗[k] Q ≃ₗ[k] (P →ₗ[k] I) :=
  (TensorProduct.comm k I Q).trans ((b.rTensor I).trans (dualTensorHomEquiv k P I))

@[simp] theorem tensorPairing_tmul (b : Q ≃ₗ[k] Module.Dual k P) (i : I) (q : Q) (p : P) :
    tensorPairing b (i ⊗ₜ q) p = b q p • i := by
  simp [tensorPairing]

/-- The tensor-valued graph map as a coefficient-valued bilinear form. -/
def formEquiv (b : Q ≃ₗ[k] Module.Dual k P) :
    (P →ₗ[k] I ⊗[k] Q) ≃ₗ[k] (P →ₗ[k] P →ₗ[k] I) :=
  LinearEquiv.arrowCongr (LinearEquiv.refl k P) (tensorPairing b)

@[simp] theorem formEquiv_apply (b : Q ≃ₗ[k] Module.Dual k P) (f : P →ₗ[k] I ⊗[k] Q) (p q : P) :
    formEquiv b f p q = tensorPairing b (f p) q := rfl

variable [Module kᵐᵒᵖ I] [IsCentralScalar k I]

local notation "R" => TrivSqZeroExt k I
local notation "X" => (R ⊗[k] P) × (R ⊗[k] Q)

private theorem tmul_eq_smul_one {V : Type*} [AddCommGroup V] [Module k V] (r : R) (x : V) :
    r ⊗ₜ[k] x = r • ((1 : R) ⊗ₜ[k] x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private theorem smul_inr (r : R) (i : I) : r • (TrivSqZeroExt.inr i : R) = TrivSqZeroExt.inr (r.fst • i) := by
  change r * TrivSqZeroExt.inr i = TrivSqZeroExt.inr (r.fst • i)
  nth_rw 1 [← TrivSqZeroExt.inl_fst_add_inr_snd_eq r]
  simp [add_mul, TrivSqZeroExt.inl_mul_inr]

private theorem inr_smul (i : I) (r : R) : (TrivSqZeroExt.inr i : R) • r = TrivSqZeroExt.inr (r.fst • i) := by
  change TrivSqZeroExt.inr i * r = _
  rw [mul_comm]
  exact smul_inr r i

variable (k I P Q) in
/-- The type of pairings on the product of the two constant modules. -/
abbrev AmbientPairing := X →ₗ[R] X →ₗ[R] R

variable {B : AmbientPairing k I P Q} {b : Q ≃ₗ[k] Module.Dual k P}
  (hCross : ∀ (q : Q) (p : P),
    (B (0, (1 : TrivSqZeroExt k I) ⊗ₜ[k] q) ((1 : TrivSqZeroExt k I) ⊗ₜ[k] p, 0)).fst = b q p)

omit [Module.Finite k P] in
include hCross in
/-- The field pairing of the reductions computes the residue of the cross pairing. -/
theorem cross_reduce (z : R ⊗[k] Q) (w : R ⊗[k] P) :
    (B (0, z) (w, 0)).fst = b (reduce z) (reduce w) := by
  induction z using TensorProduct.inductionOn with
  | tmul r q =>
    induction w using TensorProduct.inductionOn with
    | tmul s p =>
      have hr : ((0, r ⊗ₜ[k] q) : X) = r • ((0, (1 : R) ⊗ₜ[k] q) : X) :=
        Prod.ext (smul_zero r).symm (tmul_eq_smul_one r q)
      have hs : ((s ⊗ₜ[k] p, 0) : X) = s • (((1 : R) ⊗ₜ[k] p, 0) : X) :=
        Prod.ext (tmul_eq_smul_one s p) (smul_zero s).symm
      simp only [reduce_tmul, hr, hs, map_smul, LinearMap.smul_apply, smul_eq_mul,
        TrivSqZeroExt.fst_mul, hCross]
    | add z w hz hw =>
      rw [show ((z + w, 0) : X) = (z, 0) + (w, 0) from Prod.ext rfl (zero_add _).symm]
      simp only [map_add, TrivSqZeroExt.fst_add, hz, hw]
  | add z t hz ht =>
    rw [show ((0, z + t) : X) = (0, z) + (0, t) from Prod.ext (zero_add _).symm rfl]
    simp only [map_add, LinearMap.add_apply, TrivSqZeroExt.fst_add, hz, ht]

include hCross in
/-- In a cross pairing with an ideal-valued second-factor vector, only the
reduction of the scalar pairing contributes. -/
theorem cross_idealTensor (z : I ⊗[k] Q) (w : R ⊗[k] P) :
    B (0, idealTensor z) (w, 0) = (TrivSqZeroExt.inr (tensorPairing b z (reduce w)) : R) := by
  induction z using TensorProduct.inductionOn with
  | tmul i q =>
    rw [SquareZeroTensorGraph.idealTensor_tmul, tmul_eq_smul_one (TrivSqZeroExt.inr i : R) q]
    rw [show ((0, (TrivSqZeroExt.inr i : R) • ((1 : R) ⊗ₜ[k] q)) : X) =
        (TrivSqZeroExt.inr i : R) • ((0, (1 : R) ⊗ₜ[k] q) : X) from
        Prod.ext (smul_zero _).symm rfl]
    rw [map_smul, LinearMap.smul_apply, inr_smul, cross_reduce hCross]
    simp
  | add z t hz ht =>
    rw [map_add (idealTensor (k := k) (I := I) (V := Q)), show ((0, idealTensor z + idealTensor t) : X) =
      (0, idealTensor z) + (0, idealTensor t) from Prod.ext (zero_add _).symm rfl]
    simp only [map_add, LinearMap.add_apply, hz, ht, TrivSqZeroExt.inr_add]

omit [Module.Finite k P] in
private theorem pairing_idealTensor_fst (x : X) (z : I ⊗[k] Q) :
    (B x (0, idealTensor z)).fst = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul i q =>
    rw [SquareZeroTensorGraph.idealTensor_tmul, tmul_eq_smul_one (TrivSqZeroExt.inr i : R) q]
    rw [show ((0, (TrivSqZeroExt.inr i : R) • ((1 : R) ⊗ₜ[k] q)) : X) =
        (TrivSqZeroExt.inr i : R) • ((0, (1 : R) ⊗ₜ[k] q) : X) from
        Prod.ext (smul_zero _).symm rfl]
    rw [map_smul, inr_smul, TrivSqZeroExt.fst_inr]
  | add z t hz ht =>
    rw [map_add (idealTensor (k := k) (I := I) (V := Q)), show ((0, idealTensor z + idealTensor t) : X) =
      (0, idealTensor z) + (0, idealTensor t) from Prod.ext (zero_add _).symm rfl]
    simp only [map_add, TrivSqZeroExt.fst_add, hz, ht, add_zero]

omit [Module.Finite k P] in
private theorem pairing_idealTensors (z t : I ⊗[k] Q) : B (0, idealTensor z) (0, idealTensor t) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul i q =>
    rw [SquareZeroTensorGraph.idealTensor_tmul, tmul_eq_smul_one (TrivSqZeroExt.inr i : R) q]
    rw [show ((0, (TrivSqZeroExt.inr i : R) • ((1 : R) ⊗ₜ[k] q)) : X) =
        (TrivSqZeroExt.inr i : R) • ((0, (1 : R) ⊗ₜ[k] q) : X) from
        Prod.ext (smul_zero _).symm rfl]
    rw [map_smul, LinearMap.smul_apply, inr_smul, pairing_idealTensor_fst, zero_smul,
      TrivSqZeroExt.inr_zero]
  | add z t hz ht =>
    rw [map_add (idealTensor (k := k) (I := I) (V := Q)), show ((0, idealTensor z + idealTensor t) : X) =
      (0, idealTensor z) + (0, idealTensor t) from Prod.ext (zero_add _).symm rfl]
    simp only [map_add, LinearMap.add_apply, hz, ht, add_zero]

variable (hSkew : ∀ x y, B x y = -B y x)
  (hIso : ∀ u v : TrivSqZeroExt k I ⊗[k] P, B (u, 0) (v, 0) = 0)

include hCross hSkew hIso in
private theorem pairing_graph (f : P →ₗ[k] I ⊗[k] Q) (x y : R ⊗[k] P) :
    B (x, idealTensor (f (reduce x))) (y, idealTensor (f (reduce y))) =
      (TrivSqZeroExt.inr (formEquiv b f (reduce x) (reduce y) - formEquiv b f (reduce y) (reduce x)) : R) := by
  let tx := idealTensor (f (reduce x))
  let ty := idealTensor (f (reduce y))
  change B (x, tx) (y, ty) = _
  rw [show ((x, tx) : X) = (x, 0) + (0, tx) from Prod.ext (add_zero _).symm (zero_add _).symm,
    show ((y, ty) : X) = (y, 0) + (0, ty) from Prod.ext (add_zero _).symm (zero_add _).symm]
  simp only [map_add, LinearMap.add_apply, hIso, tx, ty, pairing_idealTensors, zero_add, add_zero]
  rw [hSkew (x, 0), cross_idealTensor hCross, cross_idealTensor hCross]
  simp only [formEquiv_apply, TrivSqZeroExt.inr_sub]
  abel

include hCross hSkew hIso in
/-- A graph lifting the first factor is isotropic exactly when its coefficient
form is symmetric. -/
theorem lift_isotropic_iff (f : P →ₗ[k] I ⊗[k] Q) :
    (∀ x ∈ (SquareZeroTensorGraph.lift f).1, ∀ y ∈ (SquareZeroTensorGraph.lift f).1, B x y = 0) ↔
    (∀ x y, formEquiv b f x y = formEquiv b f y x) := by
  constructor
  · intro h p q
    let x : R ⊗[k] P := (1 : R) ⊗ₜ p
    let y : R ⊗[k] P := (1 : R) ⊗ₜ q
    have h' := h _ ((mem_lift_iff f (x, idealTensor (f (reduce x)))).2 rfl)
      _ ((mem_lift_iff f (y, idealTensor (f (reduce y)))).2 rfl)
    rw [pairing_graph hCross hSkew hIso] at h'
    exact sub_eq_zero.mp (by simpa [x, y] using congrArg TrivSqZeroExt.snd h')
  · intro h x hx y hy
    obtain ⟨x, z⟩ := x
    obtain ⟨y, t⟩ := y
    have hz := (mem_lift_iff f (x, z)).mp hx
    have ht := (mem_lift_iff f (y, t)).mp hy
    change z = _ at hz
    change t = _ at ht
    rw [hz, ht, pairing_graph hCross hSkew hIso, h, sub_self, TrivSqZeroExt.inr_zero]

include hCross hSkew hIso in
/-- For an isotropic graph, its annihilator equals the graph. The reduced
cross pairing is perfect, and its coefficient pairing detects any remaining
vertical element in the square-zero ideal. -/
theorem lift_selfOrthogonal_iff (f : P →ₗ[k] I ⊗[k] Q) :
    (∀ y, y ∈ (SquareZeroTensorGraph.lift f).1 ↔
      ∀ x ∈ (SquareZeroTensorGraph.lift f).1, B x y = 0) ↔
    (∀ x y, formEquiv b f x y = formEquiv b f y x) := by
  let M := (SquareZeroTensorGraph.lift f).1
  rw [← lift_isotropic_iff hCross hSkew hIso]
  constructor
  · intro h x hx y hy
    exact (h y).mp hy x hx
  · intro h y
    constructor
    · intro hy x hx
      exact h x hx y hy
    · intro hy
      let y₀ : X := (y.1, idealTensor (f (reduce y.1)))
      have hy₀ : y₀ ∈ M := (mem_lift_iff f y₀).2 rfl
      let z := y.2 - y₀.2
      have hz (x : X) (hx : x ∈ M) : B (0, z) x = 0 := by
        have hs : ((0, z) : X) = y - y₀ := Prod.ext (sub_self _).symm rfl
        rw [hs, hSkew, map_sub, hy x hx, h x hx y₀ hy₀, sub_self, neg_zero]
      have hr : reduce z = 0 := by
        apply b.injective
        ext p
        let w : R ⊗[k] P := (1 : R) ⊗ₜ p
        let t := f (reduce w)
        have ht := hz (w, idealTensor t) ((mem_lift_iff f _).2 rfl)
        have he : (B (0, z) (w, 0)).fst = 0 := by
          rw [show ((w, idealTensor t) : X) = (w, 0) + (0, idealTensor t) from
              Prod.ext (add_zero _).symm (zero_add _).symm, map_add] at ht
          simpa only [TrivSqZeroExt.fst_add, pairing_idealTensor_fst, add_zero, TrivSqZeroExt.fst_zero]
            using congrArg TrivSqZeroExt.fst ht
        simpa [cross_reduce hCross, w] using he
      have hrepr : z = idealTensor (SquareZeroTensorGraph.coefficients z) := by
        simpa [hr] using SquareZeroTensorGraph.tensor_eq_reduce_add_idealTensor z
      have hc : SquareZeroTensorGraph.coefficients z = 0 := by
        apply (tensorPairing b).injective
        ext p
        let w : R ⊗[k] P := (1 : R) ⊗ₜ p
        let t := f (reduce w)
        have ht := hz (w, idealTensor t) ((mem_lift_iff f _).2 rfl)
        rw [hrepr, show ((w, idealTensor t) : X) = (w, 0) + (0, idealTensor t) from
            Prod.ext (add_zero _).symm (zero_add _).symm, map_add, pairing_idealTensors,
            add_zero, cross_idealTensor hCross] at ht
        simpa [w] using congrArg TrivSqZeroExt.snd ht
      have hzero : z = 0 := by rw [hrepr, hc, map_zero]
      exact (mem_lift_iff f y).2 (sub_eq_zero.mp hzero)

variable {J : Type*} [AddCommGroup J] [Module k J]

omit [Module kᵐᵒᵖ I] [IsCentralScalar k I] in
/-- The bilinear form associated to a graph changes coefficients by
postcomposition. -/
theorem formEquiv_mapCoefficients (b : Q ≃ₗ[k] Module.Dual k P) (φ : I →ₗ[k] J)
    (f : P →ₗ[k] I ⊗[k] Q) (x y : P) :
    formEquiv b ((TensorProduct.map φ LinearMap.id).comp f) x y = φ (formEquiv b f x y) := by
  simp only [formEquiv_apply, LinearMap.comp_apply]
  generalize f x = z
  induction z using TensorProduct.inductionOn with
  | tmul i q => simp
  | add u v hu hv => simp [hu, hv]

end Langlands.LinearAlgebra.SquareZeroGraphPairing

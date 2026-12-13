import Langlands.Geometry.FormalGroup.DieudonneCovectorCoordinateRecursion
import Langlands.Algebra.PTorsionHopf.AugmentationCocycle

/-! # Lifting primitive Witt covectors through Verschiebung -/

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct WithConv

namespace Langlands.DieudonneCovectors

open WittCovector GroupScheme.Cartier.FiniteDual Algebra.PTorsionHopf

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
  {A : Type u} [CommRing A] [Bialgebra k A] [CharP A p]

attribute [local instance] Full.residueModule
private local instance squareCharP : CharP (A ⊗[k] A) p := bialgebraCharP p k _

local notation "Δ" => Bialgebra.comulAlgHom k A
local notation "ι₁" => (includeLeft : A →ₐ[k] A ⊗[k] A)
local notation "ι₂" => (includeRight : A →ₐ[k] A ⊗[k] A)
local notation "D" => Dual k A

/-- The lift of a covector obtained by putting zero in the initial position. -/
def zeroLift (x : Full p A) : Full p A := by
  refine ⟨fun i => Nat.casesOn i 0 x.coeff, ?_⟩
  obtain ⟨B,hB⟩ := x.exists_tailBound
  refine ⟨{ B with start := B.start + 1 }, ?_⟩
  rintro (_ | i) hi
  · change B.start + 1 ≤ 0 at hi
    omega
  · exact hB i (Nat.le_of_succ_le_succ hi)

/-- The zero-coordinate discrepancy in the primitive identity of the zero lift. -/
def liftDefect (x : primitives p k A) : A ⊗[k] A :=
  (Full.map ι₁ (zeroLift p x.val) + Full.map ι₂ (zeroLift p x.val) -
    Full.map Δ (zeroLift p x.val)).coeff 0

theorem liftDefect_spec (x : primitives p k A) :
    Full.map ι₁ (zeroLift p x.val) + Full.map ι₂ (zeroLift p x.val) =
      Full.map Δ (zeroLift p x.val) + Full.single p k _ (liftDefect p k x) := by
  rw [add_comm (Full.map Δ _), ← sub_eq_iff_eq_add]
  apply eq_single_of_verschiebung_zero
  rw [map_sub, map_add, ← Full.map_verschiebung, ← Full.map_verschiebung,
    ← Full.map_verschiebung, sub_eq_zero]
  exact ((mem_primitives_iff p k A).mp x.property).symm

section Points

variable {B : Type u} [CommRing B] [Algebra k B]

private def pairPoint (f g : WithConv (A →ₐ[k] B)) : A ⊗[k] A →ₐ[k] B :=
  Algebra.TensorProduct.lift f.ofConv g.ofConv (fun _ _ => Commute.all _ _)

private theorem pairPoint_tmul (f g : WithConv (A →ₐ[k] B)) (a b : A) :
    pairPoint k f g (a ⊗ₜ[k] b) = f a * g b := lift_tmul _ _ _ _ _

variable [CharP B p]

private theorem liftDefect_eval (x : primitives p k A) (f g : WithConv (A →ₐ[k] B)) :
    Full.single p k B (pairPoint k f g (liftDefect p k x)) =
      Full.map f.ofConv (zeroLift p x.val) + Full.map g.ofConv (zeroLift p x.val) -
        Full.map (f * g).ofConv (zeroLift p x.val) := by
  have he : (f * g).ofConv = (pairPoint k f g).comp Δ := AlgHom.ext (AlgHom.convMul_apply f g)
  have h := congrArg (Full.map (pairPoint k f g)) (liftDefect_spec p k x)
  rw [map_add, map_add, Full.map_single] at h
  simp only [← LinearMap.comp_apply, ← Full.map_comp, ← he] at h
  unfold pairPoint at h
  rw [lift_comp_includeLeft, lift_comp_includeRight'] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.symm

private theorem liftDefect_assoc (x : primitives p k A) (f g h : WithConv (A →ₐ[k] B)) :
    pairPoint k (f * g) h (liftDefect p k x) + pairPoint k f g (liftDefect p k x) =
    pairPoint k f (g * h) (liftDefect p k x) + pairPoint k g h (liftDefect p k x) := by
  apply Full.single_injective p k B
  rw [map_add, map_add, liftDefect_eval, liftDefect_eval, liftDefect_eval, liftDefect_eval,
    mul_assoc]
  abel

end Points

@[simp] theorem tensorPair_tmul (ξ η : D) (a b : A) :
    tensorPair k ξ η (a ⊗ₜ[k] b) = ξ a * η b := by
  simp [tensorPair]

private theorem tensorPair_comul (ξ η : D) (a : A) :
    tensorPair k ξ η (Coalgebra.comul a) = (ξ * η) a := by
  rw [LinearMap.convMul_apply]
  rfl

section Triple

variable {B : Type u} [CommRing B] [Algebra k B]
  (f g h : WithConv (A →ₐ[k] B)) (φ : B →ₗ[k] k) (ξ η θ : Dual k A)
  (he : ∀ a b c, φ (f a * g b * h c) = ξ a * η b * θ c)

include he

private theorem triple_left (a b : A) :
    φ ((f * g) a * h b) = (ξ * η) a * θ b := by
  rw [AlgHom.convMul_apply, ← tensorPair_comul]
  induction Coalgebra.comul (R := k) a using TensorProduct.inductionOn with
  | tmul x y => rw [lift_tmul, tensorPair_tmul, he]
  | add s t hs ht => rw [map_add, add_mul, map_add, hs, ht, map_add, add_mul]

private theorem triple_right (a b : A) :
    φ (f a * (g * h) b) = ξ a * (η * θ) b := by
  rw [AlgHom.convMul_apply, ← tensorPair_comul]
  induction Coalgebra.comul (R := k) b using TensorProduct.inductionOn with
  | tmul x y => rw [lift_tmul, tensorPair_tmul, ← mul_assoc, he, mul_assoc]
  | add s t hs ht => rw [map_add, mul_add, map_add, hs, ht, map_add, mul_add]

private theorem triple_eval (d : A ⊗[k] A) :
    φ (pairPoint k (f * g) h d + pairPoint k f g d) =
        tensorPair k (ξ * η) θ d + θ 1 * tensorPair k ξ η d ∧
    φ (pairPoint k f (g * h) d + pairPoint k g h d) =
        tensorPair k ξ (η * θ) d + ξ 1 * tensorPair k η θ d := by
  induction d using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [map_add, pairPoint_tmul, tensorPair_tmul, triple_left k f g h φ ξ η θ he,
      triple_right k f g h φ ξ η θ he]
    have h₁ := he a b 1
    have h₂ := he 1 a b
    rw [map_one, mul_one, mul_comm _ (θ 1)] at h₁
    rw [map_one, one_mul, mul_assoc] at h₂
    rw [h₁, h₂]
    exact ⟨rfl, rfl⟩
  | add s t hs ht =>
    simp only [map_add, mul_add] at *
    constructor
    · linear_combination hs.1 + ht.1
    · linear_combination hs.2 + ht.2

end Triple

private theorem defect_cocycle (x : primitives p k A) (ξ η θ : D) :
    tensorPair k (ξ * η) θ (liftDefect p k x) + θ 1 * tensorPair k ξ η (liftDefect p k x) =
    tensorPair k ξ (η * θ) (liftDefect p k x) + ξ 1 * tensorPair k η θ (liftDefect p k x) := by
  let T := A ⊗[k] (A ⊗[k] A)
  let : CharP T p := bialgebraCharP p k T
  let f : WithConv (A →ₐ[k] T) := toConv includeLeft
  let g : WithConv (A →ₐ[k] T) := toConv (includeRight.comp ι₁)
  let h : WithConv (A →ₐ[k] T) := toConv (includeRight.comp ι₂)
  let φ : T →ₗ[k] k := (mulTensor ξ (mulTensor η θ)).ofConv
  have he (a b c : A) : φ (f a * g b * h c) = ξ a * η b * θ c := by
    change (mulTensor ξ (mulTensor η θ)).ofConv ((a ⊗ₜ[k] (1 : A ⊗[k] A)) *
      ((1 : A) ⊗ₜ[k] (b ⊗ₜ[k] 1)) * ((1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] c))) = _
    rw [tmul_mul_tmul, mul_one, one_mul, tmul_mul_tmul, mul_one, tmul_mul_tmul, mul_one,
      one_mul, mulTensor_apply_tmul, mulTensor_apply_tmul, mul_assoc]
  obtain ⟨hl, hr⟩ := triple_eval k f g h φ ξ η θ he (liftDefect p k x)
  rw [← hl, ← hr, liftDefect_assoc]

private theorem defect_normalized (x : primitives p k A) (η : D) :
    tensorPair k 1 η (liftDefect p k x) = 0 := by
  let e : WithConv (A →ₐ[k] A) := 1
  let i := toConv (AlgHom.id k A)
  have h (d : A ⊗[k] A) : tensorPair k 1 η d = η (pairPoint k e i d) := by
    induction d using TensorProduct.inductionOn with
    | tmul a b =>
      rw [tensorPair_tmul, pairPoint_tmul]
      change Coalgebra.counit (R := k) a * η b =
        η (algebraMap k A (Coalgebra.counit (R := k) a) * b)
      rw [← Algebra.smul_def, map_smul, smul_eq_mul]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have he : Full.map e.ofConv (zeroLift p x.val) = 0 := by
    apply Full.ext
    intro n
    rw [Full.map_coeff, Full.coeff_zero]
    cases n with
    | zero => exact map_zero e.ofConv
    | succ n =>
      change algebraMap k A (Bialgebra.counitAlgHom k A (x.val.coeff n)) = 0
      rw [counit_coeff_eq_zero, map_zero]
  have hd : pairPoint k e i (liftDefect p k x) = 0 := by
    apply Full.single_injective p k A
    rw [liftDefect_eval, he, zero_add, show e * i = i from one_mul i, sub_self, map_zero]
  rw [h, hd, map_zero]

variable [Coalgebra.IsCocomm k A]

private theorem defect_symmetric (x : primitives p k A) (ξ η : D) :
    tensorPair k ξ η (liftDefect p k x) = tensorPair k η ξ (liftDefect p k x) := by
  let f := toConv ι₁
  let g := toConv ι₂
  have h (d : A ⊗[k] A) :
      tensorPair k ξ η (pairPoint k f g d) = tensorPair k ξ η d ∧
      tensorPair k ξ η (pairPoint k g f d) = tensorPair k η ξ d := by
    induction d using TensorProduct.inductionOn with
    | tmul a b =>
      rw [pairPoint_tmul, pairPoint_tmul]
      change tensorPair k ξ η ((a ⊗ₜ[k] (1 : A)) * (1 ⊗ₜ[k] b)) = _ ∧
        tensorPair k ξ η (((1 : A) ⊗ₜ[k] a) * (b ⊗ₜ[k] 1)) = _
      simp [tmul_mul_tmul, mul_comm]
    | add s t hs ht => simp only [map_add, hs.1, hs.2, ht.1, ht.2, and_self]
  have hd : pairPoint k f g (liftDefect p k x) = pairPoint k g f (liftDefect p k x) := by
    apply Full.single_injective p k _
    rw [liftDefect_eval, liftDefect_eval, add_comm, mul_comm f g]
  rw [← (h _).1, hd, (h _).2]

variable [Module.Finite k A]

omit [Coalgebra.IsCocomm k A] in
private theorem tensorPair_eq_dual (ξ η : D) :
    tensorPair k ξ η = tensorDual (ξ ⊗ₜ[k] η) :=
  TensorProduct.ext' fun a b => by rw [tensorPair_tmul, tensorDual_tmul]

private def defectForm (d : A ⊗[k] A) : D →ₗ[k] D →ₗ[k] k :=
  TensorProduct.curry ((Module.Dual.eval k _ d).comp tensorDual.toLinearMap)

omit [Coalgebra.IsCocomm k A] in
private theorem defectForm_apply (d : A ⊗[k] A) (ξ η : D) :
    defectForm k d ξ η = tensorPair k ξ η d := by
  rw [tensorPair_eq_dual]
  rfl

/-- The bilinear discrepancy on the convolution dual of the coordinate algebra. -/
def liftCocycle (x : primitives p k A) : AugmentationCocycle k D where
  form := defectForm k (liftDefect p k x)
  normalized η := by rw [defectForm_apply, defect_normalized]
  symmetric ξ η := by rw [defectForm_apply, defectForm_apply, defect_symmetric]
  cocycle ξ η θ := by
    simp only [defectForm_apply]
    exact defect_cocycle p k x ξ η θ

omit [Coalgebra.IsCocomm k A] in
theorem tensorPair_ext {d e : A ⊗[k] A}
    (h : ∀ ξ η : D, tensorPair k ξ η d = tensorPair k ξ η e) : d = e := by
  apply (Module.evalEquiv k (A ⊗[k] A)).injective
  apply LinearMap.ext
  intro l
  obtain ⟨t, rfl⟩ := tensorDual.surjective l
  change tensorDual t d = tensorDual t e
  induction t using TensorProduct.inductionOn with
  | tmul ξ η => rw [← tensorPair_eq_dual, h]
  | add s t hs ht => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

theorem liftCocycle_pow (x : primitives p k A) (ξ : D) (hξ : ξ 1 = 0) :
    (liftCocycle p k x).form (ξ ^ (p - 1)) ξ = ξ (x.val.coeff 0) ^ p := by
  change defectForm k (liftDefect p k x) _ _ = _
  rw [defectForm_apply]
  exact tensorPair_pow_of_defect p k (zeroLift p x.val) rfl x.property _
    (liftDefect_spec p k x) ξ hξ

private theorem exists_correcting_element
    (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ)
    (x : primitives p k A) (hx : ∃ a : A, coordinateVerschiebung p k A a = x.val.coeff 0) :
    ∃ b : A, Δ b = ι₁ b + ι₂ b + liftDefect p k x := by
  obtain ⟨a, ha⟩ := hx
  have hp (ξ : D) (hξ : ξ ^ p = 0) : (liftCocycle p k x).form (ξ ^ (p - 1)) ξ = 0 := by
    have he : Bialgebra.counitAlgHom k D ξ = 0 := eq_zero_of_pow_eq_zero
      (n := p) (by rw [← map_pow, hξ, map_zero])
    rw [liftCocycle_pow p k x ξ he, ← ha, coordinateVerschiebung_pairing, hξ]
    simp [zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨l, hl⟩ := (liftCocycle p k x).exists_coboundary p hnil hp
  obtain ⟨b, hb⟩ := (bidualLinear k A).surjective (toConv l)
  have he (ξ : D) : ξ b = l ξ := congrArg (fun w : Dual k D => w.ofConv ξ) hb
  refine ⟨b, tensorPair_ext k fun ξ η => ?_⟩
  change tensorPair k ξ η (Coalgebra.comul b) =
    tensorPair k ξ η (b ⊗ₜ[k] (1 : A) + 1 ⊗ₜ[k] b + liftDefect p k x)
  rw [tensorPair_comul, map_add, map_add, tensorPair_tmul, tensorPair_tmul, he, he, he,
    hl, ← defectForm_apply, mul_comm (l ξ), add_comm (η 1 * l ξ)]
  rfl

/-- For a finite coordinate algebra with local convolution dual, a primitive
covector lifts under Verschiebung if its initial entry lies in the image
of coordinate Verschiebung. -/
theorem exists_verschiebung_preimage
    (hnil : ∀ ξ : D, ξ 1 = 0 → IsNilpotent ξ)
    (x : primitives p k A) (hx : ∃ a : A, coordinateVerschiebung p k A a = x.val.coeff 0) :
    ∃ y : primitives p k A, verschiebung p k A y = x := by
  obtain ⟨b, hb⟩ := exists_correcting_element p k hnil x hx
  have hy : zeroLift p x.val + Full.single p k A b ∈ primitives p k A := by
    rw [mem_primitives_iff, map_add, map_add, map_add, Full.map_single, Full.map_single,
      Full.map_single, hb, map_add, map_add, add_add_add_comm (Full.map ι₁ _),
      liftDefect_spec]
    abel
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  change Full.verschiebung (k := k) (zeroLift p x.val + Full.single p k A b) = x.val
  rw [map_add]
  have hs : Full.verschiebung (k := k) (Full.single p k A b) = 0 := by
    apply Full.ext
    intro i
    rw [Full.verschiebung_coeff, Full.single_coeff, ite_eq_right (Nat.succ_ne_zero _),
      Full.coeff_zero]
  rw [hs, add_zero]
  rfl

end Langlands.DieudonneCovectors

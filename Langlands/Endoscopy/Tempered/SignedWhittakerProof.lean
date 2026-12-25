import Langlands.Endoscopy.Tempered.SignedWhittakerStatement
import Langlands.Endoscopy.Classification.SignedTensorProof

/-! # Invariance under signed permutations on Whittaker slices -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Classification
open scoped TensorProduct

universe i b v

/-- A one-dimensional space of functionals has a member `ℓ` and a vector `x`
such that every member `f` satisfies `f y = ℓ y * f x`. -/
private theorem dualBasisPoint {V : Type v} [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℂ (Module.Dual ℂ V)) (h : Module.finrank ℂ L = 1) :
    ∃ (ℓ : Module.Dual ℂ V) (x : V), ℓ ∈ L ∧ ∀ f ∈ L, ∀ y, f y = ℓ y * f x := by
  obtain ⟨ω, hω, hw⟩ := finrank_eq_one_iff'.mp h
  obtain ⟨x, hx⟩ : ∃ x : V, ω.val x ≠ 0 := by
    by_contra! h0
    exact hω (Subtype.ext (LinearMap.ext h0))
  refine ⟨ω.val, (ω.val x)⁻¹ • x, ω.property, ?_⟩
  intro f hf y
  obtain ⟨a, ha⟩ := hw ⟨f, hf⟩
  have eq : a • ω.val = f := congrArg Subtype.val ha
  rw [← eq, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hx, mul_one, mul_comm]

/-- If each slice of `Ω` factors through `ℓ j` with value at `x j` as constant,
then `Ω` on a pure tensor is the product of the `ℓ j` times its value at `x`. -/
private theorem sliceProduct {I : Type i} [Fintype I] [DecidableEq I] {V : I → Type v}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (Ω : Module.Dual ℂ (⨂[ℂ] j, V j)) (ℓ : ∀ j, Module.Dual ℂ (V j)) (x : ∀ j, V j)
    (hs : ∀ (a : ∀ j, V j) (j : I) (y : V j),
      Ω (PiTensorProduct.tprod ℂ (Function.update a j y)) =
        ℓ j y * Ω (PiTensorProduct.tprod ℂ (Function.update a j (x j))))
    (y : ∀ j, V j) :
    Ω (PiTensorProduct.tprod ℂ y) = (∏ j, ℓ j (y j)) * Ω (PiTensorProduct.tprod ℂ x) := by
  have h (S : Finset I) :
      Ω (PiTensorProduct.tprod ℂ (S.piecewise y x)) =
        (∏ j ∈ S, ℓ j (y j)) * Ω (PiTensorProduct.tprod ℂ x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.piecewise_insert, hs, Function.update_eq_self_iff.mpr
        (S.piecewise_eq_of_notMem y x hj).symm, ih, Finset.prod_insert hj, mul_assoc]
  simpa using h Finset.univ

/-- A functional fixed by precomposition with the twist takes the same value on
a transported entry, whatever its sign. -/
private theorem entryFixed {B : Type b} {V : B → Type v}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (T : ∀ a, V a ≃ₗ[ℂ] V a) (ℓ : ∀ a, Module.Dual ℂ (V a))
    {a b : B} (h : a = b) (fix : (ℓ b).comp (T b).toLinearMap = ℓ b)
    (ε : ZMod 2) (x : V a) :
    ℓ b (SignedTensor.entry (fun a => ⇑(T a)) h ε x) = ℓ a x := by
  subst b
  unfold SignedTensor.entry flipBy
  split
  · rfl
  exact LinearMap.congr_fun fix x

/-- A functional whose slices lie in one-dimensional lines of twist-fixed
functionals is invariant under every label-preserving signed permutation. -/
theorem signedWhittaker : SignedWhittakerStatement.{i,b,v} := by
  classical
  intro I _ _ B V _ _ d T L hdim hfix Ω hs σ h ε
  have hchoose (a : B) : ∃ (ℓ : Module.Dual ℂ (V a)) (x : V a), ℓ ∈ L a ∧
      (a ∈ Set.range d → ∀ f ∈ L a, ∀ y, f y = ℓ y * f x) := by
    by_cases ha : a ∈ Set.range d
    · obtain ⟨j, rfl⟩ := ha
      obtain ⟨ℓ, x, hℓ, hx⟩ := dualBasisPoint _ (hdim j)
      exact ⟨ℓ, x, hℓ, fun _ => hx⟩
    exact ⟨0, 0, (L a).zero_mem, fun h => (ha h).elim⟩
  choose ℓ x hℓ hx using hchoose
  have fac := sliceProduct Ω (fun j => ℓ (d j)) (fun j => x (d j))
    (fun a j y => hx (d j) ⟨j, rfl⟩ _ (hs a j) y)
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change Ω (SignedTensor.action d T σ h ε (PiTensorProduct.tprod ℂ y)) =
    Ω (PiTensorProduct.tprod ℂ y)
  rw [SignedTensor.action_tprod, fac, fac y]
  congr 1
  apply Fintype.prod_equiv σ.symm
  intro j
  exact entryFixed T ℓ (SignedTensor.source h j) (hfix j ⟨_, hℓ _⟩) _ _

end Langlands.Endoscopy.Tempered

import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Convex
import Langlands.Endoscopy.Classical.EvenOrthogonalBinary
import Langlands.Endoscopy.Classical.EvenOrthogonalSource
import Langlands.Endoscopy.Packet.EvenComparison
import Langlands.Endoscopy.Real.EvenLabelsStatement
import Langlands.Endoscopy.Real.OrthogonalSectionStatement

/-! # The centralizer in the split binary case -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Packet Multiplicative

universe u

local notation "Δ" => Multiplicative (ZMod 2)

/-- Change from additive determinant parity to determinant signs. -/
def binarySigns : Δ ≃* ℤˣ where
  toFun a := if a = 1 then 1 else -1
  invFun s := if s = 1 then 1 else ofAdd 1
  left_inv := by decide
  right_inv s := by rcases Int.units_eq_one_or s with rfl | rfl <;> decide
  map_mul' := by decide

/-- A quadratic character occurring twice, with both lines in one class. -/
abbrev binaryFamily := Packet.Examples.twoOdd 0

theorem binary_det (x : A Bool) : binaryFamily.det x = x true + x false := by
  simp [GoodFamily.det, dimParity, binaryFamily, Packet.Examples.twoOdd]

theorem binary_even : binaryFamily.det (z Bool) = 0 := by
  rw [binary_det]
  exact CharTwo.add_self_eq_zero _

/-- On the two identical lines, the determinant identifies the entire full
packet quotient with the two components. -/
theorem binary_bijective : Function.Bijective (evenProjection binaryFamily binary_even) := by
  have hk : Function.Injective (binaryFamily.evenDet binary_even) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := binaryFamily.centralRelations.mkQ_surjective y
    change binaryFamily.det x = 0 at hy
    rw [binary_det] at hy
    have hxy : x false = x true := by
      apply add_left_cancel (a := x true)
      rw [hy, CharTwo.add_self_eq_zero]
    have he : x = x true • z Bool := by
      funext i
      cases i <;> simp [Packet.z, hxy]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, he]
    exact (le_sup_right : Submodule.span (ZMod 2) {z Bool} ≤ binaryFamily.centralRelations)
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  exact ⟨fun _ _ h => congrArg ofAdd (hk (congrArg toAdd h)), fun a => by
    obtain ⟨x, hx⟩ := ((evenComparison binaryFamily binary_even).2.mpr
      ⟨true, by exact odd_one⟩) a.toAdd
    exact ⟨ofAdd x, congrArg ofAdd hx⟩⟩

/-- The reflected class is stable precisely when the split torus parameter
is quadratic, allowing the trivial character. -/
theorem split_binary_stable {Γ : Type u} [Group Γ] (φ : OrthogonalSection 0 (1 : Γ →* ℤˣ)) :
    φ.Stable ↔ ∀ γ, (φ.val γ).left ^ 2 = 1 := by
  obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
  have hinv (g : dual 0) : dualAction 0 (-1) g = g⁻¹ := by
    obtain ⟨t, rfl⟩ := e.surjective g
    exact (he t).2.trans (map_inv e t)
  have hc (x y : dual 0) : x * y = y * x := by
    obtain ⟨s, rfl⟩ := e.surjective x
    obtain ⟨t, rfl⟩ := e.surjective y
    rw [← map_mul, mul_comm, map_mul]
  have hid (γ : Γ) (h : dual 0) : EvenOrthogonal.twist 0 (1 : Γ →* ℤˣ) γ h = h := by
    change dualAction 0 1 h = h
    rw [map_one]
    rfl
  constructor
  · rintro ⟨h, hh⟩ γ
    have H := hh γ
    rw [hinv, hid, hc h] at H
    have hi := mul_right_cancel H
    simpa only [hi, ← sq] using inv_mul_cancel (φ.val γ).left
  · intro h
    refine ⟨1, fun γ => ?_⟩
    rw [hinv, hid, one_mul, mul_one]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq, h])

/-- In split coordinates the complex special group is connected. -/
theorem binary_connected : IsConnected (Set.range (fun g : dual 0 =>
    sourceMatrix (1 : ℂ) g.val)) := by
  obtain ⟨e, he⟩ := binary ℂ 1 1 (by simp)
  have hr : Set.range (fun g : dual 0 => sourceMatrix (1 : ℂ) g.val) =
      Set.range (binaryDiagonal (F := ℂ)) := by
    ext M
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨t, rfl⟩ := e.surjective g
      exact ⟨t, (he t).1.symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e t, (he t).1⟩
  rw [hr]
  apply isConnected_range
  apply continuous_matrix
  intro i j
  by_cases hij : i = j
  · subst j
    cases i <;> simp only [binaryDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl,
      Sum.elim_inr] <;> fun_prop
  · simp only [binaryDiagonal, Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

/-- The centralizer projection to the occurrence quotient through determinant. -/
def binaryProjection {Γ : Type u} [Group Γ] (ρ : Γ →* full 0 (1 : ℂˣ)) :
    fullParameterCentralizer ρ →* Multiplicative (binaryFamily.OEven binary_even) :=
  (MulEquiv.ofBijective _ binary_bijective).symm.toMonoidHom.comp
    (binarySigns.symm.toMonoidHom.comp (parameterComponent ρ))

/-- For a stable parameter in the split binary group the standard image is
two copies of a quadratic character. The special centralizer is infinite,
but its image is precisely the identity component of the full centralizer. -/
def SplitBinaryCentralizerStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] (φ : OrthogonalSection 0 (1 : Γ →* ℤˣ)), φ.Stable →
    (∃ χ : Γ →* ℂˣ, ∀ γ, (χ γ) ^ 2 = 1 ∧
      sourceMatrix (1 : ℂ) (φ.toFull γ) = binaryDiagonal (χ γ)) ∧
    fullParameterCentralizer φ.toFull = ⊤ ∧ specialParameterCentralizer φ.toFull = ⊤ ∧
    Infinite (specialParameterCentralizer φ.toFull) ∧
    Subsingleton (binaryFamily.SOEven binary_even) ∧
    Function.Surjective (binaryProjection φ.toFull) ∧
    ∀ g : fullParameterCentralizer φ.toFull,
      (binaryProjection φ.toFull g = 1 ↔ g.val ∈ dual 0) ∧
      (binaryProjection φ.toFull g = 1 ↔ sourceMatrix (1 : ℂ) g.val ∈
        connectedComponentIn (Set.range (fun h : fullParameterCentralizer φ.toFull =>
          sourceMatrix (1 : ℂ) h.val)) 1)

end Langlands.Endoscopy.Real

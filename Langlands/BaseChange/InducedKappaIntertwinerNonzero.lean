import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.Representation.RankinSelberg.HighlyRamified.InducedLevel
import Langlands.Representation.Parabolic.InductionSubrepresentation
import Langlands.AllField.Representation.Parabolic.NormalizedAdmissibilityProof

/-!
# The induced `κ`-operator is nonzero

If the operators `A_i` of the blocks are nonzero, the operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of the normalized product induction is nonzero
(`inducedKappaIntertwiner_ne_zero`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear

universe u uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The operator `A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` of the normalized product induction of
admissible representations is nonzero when the operators `A_i` are nonzero: a smooth induced
function with value `v₁ ⊗ ⋯ ⊗ v_r` at `1`, where `A_i v_i ≠ 0`, has image with value
`A₁ v₁ ⊗ ⋯ ⊗ A_r v_r ≠ 0` at `1`. -/
theorem inducedKappaIntertwiner_ne_zero (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
    (hπ : ∀ i, IsAdmissible (π i)) (A : ∀ i, Module.End ℂ (V i))
    (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i)) :
    inducedKappaIntertwiner B κ hκ π A hA ≠ 0 := by
  classical
  have hv : ∀ i, ∃ v : V i, A i v ≠ 0 := fun i => by
    by_contra hcon
    exact (hA i).1 (LinearMap.ext fun w => not_not.mp fun hw => hcon ⟨w, hw⟩)
  choose v hv using hv
  have hw : leviTensorOperator B A (PiTensorProduct.tprod ℂ v) ≠ 0 := by
    rw [leviTensorOperator_tprod]
    exact RankinSelberg.HighlyRamified.tprod_ne_zero_of_ne_zero _ hv
  let T := LocalFieldData.ofInstances F
  have hInfl : IsAdmissible ((B.blockTensor π).comp (B.leviProjection F)) :=
    (AllField.Parabolic.leviInflationAdmissibility F T B _ (B.blockTensor π)).mpr
      (FiniteTensor.isAdmissible_external π hπ)
  have hTw : IsAdmissible (twist (T.parabolicHalfModulus B)
      ((B.blockTensor π).comp (B.leviProjection F))) :=
    (isAdmissible_twist_iff (T.parabolicHalfModulus B) _
      (T.isOpen_ker_parabolicHalfModulus B)).mpr hInfl
  have := LocalFieldTopology.generalLinear_nonarchimedean (F := F) (n := n)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  obtain ⟨f, -, hf1⟩ := Induction.exists_valueSubrep_eval (B.parabolic F) _ hTw.1 ⊤
    ⟨PiTensorProduct.tprod ℂ v, trivial⟩
  intro h0
  apply hw
  have h := congrArg (fun L => Induction.eval (B.parabolic F) _ (L f) 1) h0
  simp only [eval_inducedKappaIntertwiner, LinearMap.zero_apply] at h
  rw [map_one, map_one, Circle.coe_one, one_smul, hf1] at h
  exact h

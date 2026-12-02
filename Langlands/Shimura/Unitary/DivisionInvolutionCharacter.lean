import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.DivisionTraceIndependence
import Langlands.JacquetLanglands.LocalGroupChange

/-! # Character comparison of local division transfers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.JacquetLanglands

section Trace

variable {F D : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]

private theorem nonempty_equiv_of_regular_trace_eq
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Dˣ V) (σ : Representation ℂ Dˣ W)
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (hρi : ρ.IsIrreducible) (hσi : σ.IsIrreducible)
    (h : ∀ x : Dˣ, IsRegular F D x → LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ W (σ x)) :
    Nonempty (ρ.Equiv σ) := by
  by_contra hne
  let τ : Bool → SmoothRep ℂ Dˣ
    | false => SmoothRep.of σ hσ
    | true => SmoothRep.of ρ hρ
  let c : Bool → ℂ
    | false => -1
    | true => 1
  let (i : Bool) : FiniteDimensional ℂ (τ i) := by
    cases i
    · exact ‹FiniteDimensional ℂ W›
    · exact ‹FiniteDimensional ℂ V›
  have hirr (i : Bool) : (τ i).representation.IsIrreducible := by
    cases i
    · exact hσi
    · exact hρi
  have hpair : Pairwise fun i j => ¬ Nonempty ((τ i).representation.Equiv (τ j).representation) := by
    intro i j hij he
    cases i <;> cases j
    · exact hij rfl
    · exact hne (he.map Representation.Equiv.symm)
    · exact hne he
    · exact hij rfl
  have hz := coeff_eq_zero_of_traceSum_isRegular F D τ hirr hpair c fun x hx => by
    rw [Fintype.sum_bool]
    change 1 * LinearMap.trace ℂ V (ρ x) + (-1) * LinearMap.trace ℂ W (σ x) = 0
    simp [h x hx]
  exact one_ne_zero (congrFun hz true)

end Trace

section Transfers

variable {F D F' D' : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
  [DivisionRing D'] [Algebra F' D'] [FiniteDimensional F' D'] [Algebra.IsCentral F' D']
  [TopologicalSpace D'] [IsModuleTopology F' D'] {n : ℕ}

attribute [local instance] generalLinear_t2Space generalLinear_locallyCompactSpace
  generalLinear_totallyDisconnectedSpace

/-- Character matching identifies two division factors when the change of
local groups preserves regular pairs and identifies the split factors. -/
theorem nonempty_equiv_division_comp_of_matches
    {V W V' W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    {π : Representation ℂ (GeneralLinear n F) V} {τ : Representation ℂ Dˣ W}
    {π' : Representation ℂ (GeneralLinear n F') V'} {τ' : Representation ℂ D'ˣ W'}
    (h : IsJacquetLanglandsPair F D n π τ) (h' : IsJacquetLanglandsPair F' D' n π' τ')
    (e : GeneralLinear n F ≃ₜ* GeneralLinear n F') (d : Dˣ ≃ₜ* D'ˣ)
    (hmatch : ∀ (g : GeneralLinear n F) (x : Dˣ), Corresponds F D g x →
      Corresponds F' D' (e g) (d x))
    (E : Representation.Equiv (π'.comp e.toMonoidHom) π) :
    Nonempty (Representation.Equiv (τ'.comp d.toMonoidHom) τ) := by
  have fin : IrreducibleDivisionUnitsFiniteDimensional.{0, 0} F D :=
    irreducibleDivisionUnitsFiniteDimensional F D
  have fin' : IrreducibleDivisionUnitsFiniteDimensional.{0, 0} F' D' :=
    irreducibleDivisionUnitsFiniteDimensional F' D'
  obtain ⟨hdim, _, _, hτi, hτ, hπ, hχ⟩ := (isJacquetLanglandsPair_iff_trace fin).mp h
  obtain ⟨_, _, _, hτi', hτ', hπ', hχ'⟩ := (isJacquetLanglandsPair_iff_trace fin').mp h'
  let : FiniteDimensional ℂ W := fin τ hτ hτi
  let : FiniteDimensional ℂ W' := fin' τ' hτ' hτi'
  have hd := isAdmissible_comp_continuousMulEquiv τ' d h'.isAdmissible_right
  have hdi := (isIrreducible_comp_continuousMulEquiv_iff τ' d).mpr hτi'
  refine nonempty_equiv_of_regular_trace_eq (F := F) (τ'.comp d.toMonoidHom) τ
    hd.1 hτ hdi hτi fun x hx => ?_
  obtain ⟨g, hg⟩ := exists_corresponds_of_finrank F D hdim x hx
  have hχd := (hχ' (e g) (d x) (hmatch g x hg)).comp_equiv e
  have hχE := (hasCharacterValue_iff_of_equivariant _ _ _ hπ E.toLinearEquiv
    (fun z w => LinearMap.congr_fun (E.toIntertwiningMap.isIntertwining' z) w) g _).mp hχd
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hχE.unique (hχ g x hg))

end Transfers

end Langlands.JacquetLanglands

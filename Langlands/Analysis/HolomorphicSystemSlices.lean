import Langlands.Analysis.HolomorphicSystemPeriods

/-! # Slices of logarithmic differential systems -/

noncomputable section

open Set

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Join the coordinates of the two factors of a logarithmic domain. -/
def logarithmicSystemSlice (a : ι → ℂ) (w : κ → ℂ) : ι ⊕ κ → ℂ :=
  Sum.elim a w

variable (A : ι ⊕ κ → (κ → ℂ) → E →L[ℂ] E) (r : κ → ℝ)

local notation "B" => (fun i z => A i (coordinateExp (fun j => z (Sum.inr j))))
local notation "U" => ((fun z j => z (Sum.inr j)) ⁻¹' logarithmicDomain r)

/-- At fixed first coordinates, the solution satisfies the logarithmic system
given by the equations in the second coordinates. -/
theorem mem_holomorphicSystemSolutions_logarithmicSystemSlice_right
    {F : (ι ⊕ κ → ℂ) → E} (hF : F ∈ holomorphicSystemSolutions B U) (a : ι → ℂ) :
    (fun w => F (logarithmicSystemSlice a w)) ∈
      holomorphicSystemSolutions (fun j w => A (Sum.inr j) (coordinateExp w))
        (logarithmicDomain r) := by
  intro w hw
  let L : (κ → ℂ) →L[ℂ] (ι ⊕ κ → ℂ) :=
    ContinuousLinearMap.pi fun i => Sum.elim (fun _ => 0) ContinuousLinearMap.proj i
  have hL (v : κ → ℂ) : L v = Sum.elim (fun _ => 0) v := by
    ext i
    cases i <;> rfl
  have hslice : HasFDerivAt (logarithmicSystemSlice a) L w := by
    convert L.hasFDerivAt.add_const (logarithmicSystemSlice a 0) using 1
    ext v i
    cases i <;> simp [hL, logarithmicSystemSlice]
  have hderiv := (hF (logarithmicSystemSlice a w) hw).comp w hslice
  refine hderiv.congr_fderiv ?_
  ext1 v
  simp [systemDerivative_apply, hL, logarithmicSystemSlice, Fintype.sum_sum_type]

/-- At fixed second coordinates in the domain, the equations in the first
coordinates have constant coefficients. -/
theorem mem_holomorphicSystemSolutions_logarithmicSystemSlice_left
    {F : (ι ⊕ κ → ℂ) → E} (hF : F ∈ holomorphicSystemSolutions B U)
    {w : κ → ℂ} (hw : w ∈ logarithmicDomain r) :
    (fun a => F (logarithmicSystemSlice a w)) ∈
      holomorphicSystemSolutions (fun i _ => A (Sum.inl i) (coordinateExp w)) univ := by
  intro a _
  let L : (ι → ℂ) →L[ℂ] (ι ⊕ κ → ℂ) :=
    ContinuousLinearMap.pi fun i => Sum.elim ContinuousLinearMap.proj (fun _ => 0) i
  have hL (v : ι → ℂ) : L v = Sum.elim v (fun _ => 0) := by
    ext i
    cases i <;> rfl
  have hslice : HasFDerivAt (fun a => logarithmicSystemSlice a w) L a := by
    convert L.hasFDerivAt.add_const (logarithmicSystemSlice 0 w) using 1
    ext v i
    cases i <;> simp [hL, logarithmicSystemSlice]
  have hderiv := (hF (logarithmicSystemSlice a w) hw).comp a hslice
  refine hderiv.congr_fderiv ?_
  ext1 v
  simp [systemDerivative_apply, hL, logarithmicSystemSlice, Fintype.sum_sum_type]

end Langlands.Analysis

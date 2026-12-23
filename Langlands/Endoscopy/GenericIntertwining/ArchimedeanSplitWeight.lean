import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitHeight

/-! # The split inducing weight from the compact diagonal and exponent -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean

universe u v b

variable {F : Type*} [RCLike F]

/-- The compact diagonal coordinate. -/
def splitPhase (x : Fˣ) : Fˣ := x / splitScale F (Real.log ‖(x : F)‖)

theorem splitPhase_val (x : Fˣ) : (splitPhase x : F) = (x : F) / (‖(x : F)‖ : F) := by
  change (x : F) * (↑((splitScale F (Real.log ‖(x : F)‖))⁻¹) : F) = _
  rw [Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  change (x : F) / (↑(Real.exp (Real.log ‖(x : F)‖)) : F) = _
  rw [Real.exp_log (norm_pos_iff.mpr x.ne_zero)]

theorem splitPhase_norm (x : Fˣ) : ‖(splitPhase x : F)‖ = 1 := by
  rw [splitPhase_val, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr x.ne_zero)]

private theorem diagonal_mul (x y : Fˣ) : sl2Diag (x * y) = sl2Diag x * sl2Diag y := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2Diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Radial exponent of the inducing character, separated from its value on the unit circle. -/
def SplitRadial (η : Fˣ → ℂˣ) (m : ℕ) (v : ℂ) : Prop :=
  ∀ x, (η x : ℂ) = (η (splitPhase x) : ℂ) * (‖(x : F)‖ : ℂ) ^ ((m : ℂ) * v)

theorem SplitRadial.real (d : RealCharacterData) : SplitRadial d.character 1 d.exponent := by
  intro x
  have h : |(splitPhase x : ℝ)| = 1 := splitPhase_norm x
  rw [d.character_eq, d.character_eq, h, div_one, Complex.ofReal_one, Complex.one_cpow, mul_one,
    splitPhase_val, Nat.cast_one, one_mul]
  rfl

theorem SplitRadial.complex (d : ComplexCharacterData) : SplitRadial d.character 2 d.exponent := by
  intro x
  rw [d.character_eq, d.character_eq, splitPhase_norm, Complex.ofReal_one, Complex.one_cpow,
    mul_one, div_one, splitPhase_val, Nat.cast_ofNat]
  rfl

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {ι : SL2.G F →ₜ* G}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {ℓ : σ.Space →L[ℂ] ℂ} {η : Fˣ → ℂˣ} {m : ℕ} {s v₀ : ℂ}

/-- The inducing coordinate transforms by the specified character on norm-one units. -/
structure SplitCompact (ι : SL2.G F →ₜ* G) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ℓ : σ.Space →L[ℂ] ℂ) (η : Fˣ → ℂˣ) : Prop where
  mem : ∀ x : Fˣ, ‖(x : F)‖ = 1 → ι (sl2Diag x) ∈ P.zeroLeviSubgroup
  eigen : ∀ (x : Fˣ) (h : ‖(x : F)‖ = 1) (u : σ.Space),
    ℓ (σ.action ⟨_, mem x h⟩ u) = (η x : ℂ) * ℓ u

namespace SplitIwasawa

variable (p : SplitIwasawa ι P) (b : SplitCompact ι σ ℓ η)

private theorem upper (x : Fˣ) (y : F) :
    ι (SL2.upper x y).val = ι (sl2Diag (splitPhase x)) *
      (P.splitPartExp (Real.log ‖(x : F)‖ • p.H) : G) * ι (sl2Upper y) := by
  rw [← p.diagonal, ← map_mul, ← diagonal_mul, splitPhase, div_mul_cancel,
    ← map_mul]
  rfl

include p b in
private theorem mem (x : Fˣ) (y : F) : ι (SL2.upper x y).val ∈ P.inducingSubgroup := by
  rw [p.upper]
  exact P.inducingSubgroup.mul_mem (P.leviSubgroup_le_inducingSubgroup
    (P.leviSubgroup.mul_mem (b.mem _ (splitPhase_norm x)).1 (P.splitPartExp _).property))
    (P.nilradicalSubgroup_le_inducingSubgroup (p.unipotent y))

include b in
private theorem action (x : Fˣ) (y : F) (u : σ.Space) :
    ℓ (P.inducingRep σ ν ⟨_, p.mem b x y⟩ u) =
      Complex.exp (ν (Real.log ‖(x : F)‖ • p.H) + (P.rho (Real.log ‖(x : F)‖ • p.H) : ℂ)) *
        ((η (splitPhase x) : ℂ) * ℓ u) := by
  let z : P.leviSubgroup := ⟨_, (b.mem _ (splitPhase_norm x)).1⟩
  have hz : (z : G) ∈ P.zeroLeviSubgroup := b.mem _ (splitPhase_norm x)
  let X := Real.log ‖(x : F)‖ • p.H
  have hl : P.inducingLevi ⟨_, p.mem b x y⟩ = z * P.splitPartExp X :=
    Subtype.ext (P.inducingLevi_eq (z * P.splitPartExp X).property (p.unipotent y)
      (p.upper x y).symm)
  have he : P.zeroLeviPart (z * P.splitPartExp X) = ⟨_, hz⟩ :=
    Subtype.ext (P.zeroLeviPart_mul_splitPartExp_of_mem hz X)
  rw [P.inducingRep_apply, hl, P.splitCoord_mul_splitPartExp hz, he, _root_.smul_apply,
    map_smul, smul_eq_mul]
  exact congrArg (_ * ·) (b.eigen _ (splitPhase_norm x) u)

include b in
/-- The normalization shift comes from the value of the half sum on the diagonal. -/
theorem weight (hr : SplitRadial η m v₀) (hρ : P.rho p.H = m)
    (hν : ν p.H = (m : ℂ) * (s + v₀)) : SplitWeight ι σ ν ℓ m η s := by
  refine ⟨p.mem b, fun x y u => ?_⟩
  rw [p.action b, hr x, map_smul, map_smul, hρ, hν, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  have hn : (‖(x : F)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)
  rw [Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn,
    ← Complex.ofReal_log (norm_nonneg _), mul_assoc (η (splitPhase x) : ℂ), ← Complex.exp_add]
  ring_nf

end SplitIwasawa
end Langlands.Endoscopy.GenericIntertwining.SmoothModel

import Langlands.Endoscopy.Cover.QuadraticWeilMatrix
import Langlands.Endoscopy.TransferFactor.SL2Comparison
import Langlands.Endoscopy.TransferFactor.ChiDataCochain

/-! # Character and flip coordinates of the elliptic comparison -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Data.SL2EllipticTorus
open scoped Classical MatrixGroups QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

open Parameter

variable {F : Type} [Field F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "q₀" => parity d u
local notation "j₀" => flipLift d u

/-- Parameter with prescribed value `b` on the chosen lift of the involution. -/
def relativeParameterAt (θ : Torus d →* ℂˣ) (b : SL2.Dual) (w : W) : SL2.Dual :=
  relativeParameter d u θ w * (if w.right = 1 then 1 else b)

theorem relativeParameterAt_cocycle (θ : Torus d →* ℂˣ) (b : SL2.Dual) :
    IsDualCocycle q₀ latticeSign (relativeParameterAt d u θ b) := by
  have h : IsDualCocycle q₀ latticeSign (fun w => if w.right = 1 then 1 else b) := by
    intro w v
    have hr : (w * v).right = w.right * v.right := rfl
    simp only [dualAct_parity, hr]
    apply MonoidHom.ext
    intro z
    rcases Int.units_eq_one_or w.right with hw | hw <;>
      rcases Int.units_eq_one_or v.right with hv | hv <;> simp [hw, hv]
  exact IsDualCocycle.mul (relativeParameter_cocycle d u θ) h

theorem relativeParameter_flip (θ : Torus d →* ℂˣ) : relativeParameter d u θ j₀ = 1 := by
  change zpowersHom ℂˣ (θ (hilbertMap d 1)) = 1
  rw [map_one, map_one]
  apply MonoidHom.ext
  intro z
  change (1 : ℂˣ) ^ z.toAdd = 1
  rw [one_zpow]

theorem relativeParameterAt_flip (θ : Torus d →* ℂˣ) (b : SL2.Dual) :
    relativeParameterAt d u θ b j₀ = b := by
  have he : (flipLift d u).right ≠ 1 := by change (-1 : ℤˣ) ≠ 1; decide
  erw [relativeParameterAt, relativeParameter_flip, ite_eq_right he, one_mul]

variable {d u} [Fact (¬ IsSquare d)] [CharZero F] (hl : LocalClasses d)
  (hu : u ∉ normSubgroup d) {c : Relative d u → SL2.Dual}

include hl hu in
theorem relativeParameterAt_pair (h : IsDualCocycle (parity d u) latticeSign c) :
    relativeParameterAt d u (relativePair d u c) (c j₀) = c := by
  obtain ⟨t, ht⟩ := relativeParameter_pair hl hu h
  have he := ht j₀
  erw [relativeParameter_flip, one_mul, dualAct_flipLift] at he
  funext w
  rw [relativeParameterAt, he, ht w, dualAct_parity]
  split_ifs
  · erw [mul_inv_cancel]
  · rfl

include hl hu in
theorem relativePair_parameterAt (θ : Torus d →* ℂˣ) (b : SL2.Dual) :
    relativePair d u (relativeParameterAt d u θ b) = θ := by
  apply MonoidHom.ext
  intro z
  obtain ⟨x, rfl⟩ := hilbertMap_surjective z
  have he : (unitLift d u x).right = 1 := rfl
  erw [relativePair_apply hl hu (relativeParameterAt_cocycle d u θ b), relativeParameterAt,
    ite_eq_left he, mul_one, relativeParameter_apply]
  rfl

/-- All relative cocycles, with their character and their value on the flip as coordinates. -/
def relativeCocycleEquiv (hl : LocalClasses d) (hu : u ∉ normSubgroup d) :
    {a : W → SL2.Dual // IsDualCocycle q₀ latticeSign a} ≃ (Torus d →* ℂˣ) × SL2.Dual where
  toFun a := (relativePair d u a.val, a.val j₀)
  invFun p := ⟨_, relativeParameterAt_cocycle d u p.1 p.2⟩
  left_inv a := Subtype.ext (relativeParameterAt_pair hl hu a.property)
  right_inv p := Prod.ext (relativePair_parameterAt hl hu p.1 p.2) (relativeParameterAt_flip _ _ _ _)

variable [TopologicalSpace (Relative d u)] [IsTopologicalGroup (Relative d u)]
  (C : SL2.Choice d (Relative d u)) {s : Fˣ} {χ : (Extension d)ˣ →* ℂˣ}
  (hc : SL2.IsChoice C χ s) (hi : C.lift = unitLift d u) (hχ : IsChi d χ)

include hc hi hl hu hχ in
theorem relativeComparison_pair (h : SL2.IsComparison C c) :
    relativePair d u c = inverseRestriction χ :=
  SL2.pair_eq_inverseRestriction (relativeChoice C) hl hχ (relativeChoice_isChoice C hc hi hl hu)
    (relativeChoice_baseChange C hc hi hl hu) h

include hc hi hl hu hχ in
theorem relativeComparison_eq (h : SL2.IsComparison C c) :
    c = relativeParameterAt d u (inverseRestriction χ) (c j₀) := by
  have hco := SL2.cocycleLaw C c h
  simp only [IsDualCocycle, relativeChoice_act C hc hi] at hco
  rw [← relativeComparison_pair hl hu C hc hi hχ h, relativeParameterAt_pair hl hu hco]

include hc hi hl hu hχ in
theorem relativeComparison_conjugate (h : SL2.IsComparison C c) :
    ∃ t : SL2.Dual, ∀ w, SL2.ambientPartHom C c h w = SL2.j t *
      (torus (chiValue d u χ w) * SL2.sectionH C w) * (SL2.j t)⁻¹ :=
  (relativePair_ambient_iff hl hu C hc hi hχ h).mp (relativeComparison_pair hl hu C hc hi hχ h)

include hc hi hl hu hχ in
/-- The flip determines exactly which torus elements conjugate the two embeddings. -/
theorem relativeComparison_conjugate_iff (h : SL2.IsComparison C c) (t : SL2.Dual) :
    (∀ w, SL2.ambientPartHom C c h w = SL2.j t * relativeChiMatrix u χ w * (SL2.j t)⁻¹) ↔
      t ^ 2 = (c j₀)⁻¹ := by
  have hco := SL2.cocycleLaw C c h
  simp only [IsDualCocycle, relativeChoice_act C hc hi] at hco
  have he (w : W) : SL2.ambientPartHom C c h w = relativeMatrix hco w := by
    change (SL2.j (c w))⁻¹ * SL2.sectionH C w = _
    rw [sectionH_relative C hc hi, relativeMatrix_apply]
  simp only [he, relativeChiMatrix, relativeMatrix_conj_iff]
  constructor
  · intro ht
    have e := ht j₀
    erw [relativeParameter_flip, one_mul, dualAct_flipLift, ← mul_inv, ← sq] at e
    erw [e, inv_inv]
  · intro ht w
    have ew := congrFun (relativeComparison_eq hl hu C hc hi hχ h) w
    rw [ew, relativeParameterAt, dualAct_parity]
    have e : c j₀ = t⁻¹ * t⁻¹ := by erw [← mul_inv, ← sq, ht, inv_inv]
    split_ifs
    · erw [mul_inv_cancel]
    · rw [e]

include hc hi hl hu hχ in
theorem relativeComparison_normalized_iff (h : SL2.IsComparison C c) :
    SL2.ambientPartHom C c h = relativeChiMatrix u χ ↔ c j₀ = 1 := by
  have he := relativeComparison_conjugate_iff hl hu C hc hi hχ h 1
  rw [DFunLike.ext_iff]
  simp only [map_one, inv_one, one_mul, mul_one] at he
  erw [he, one_pow, eq_comm]
  constructor
  · intro e
    erw [← inv_inv (c j₀), e, inv_one]
  · intro e
    erw [e, inv_one]

end Langlands.Endoscopy.Cover.EndoscopicSL2

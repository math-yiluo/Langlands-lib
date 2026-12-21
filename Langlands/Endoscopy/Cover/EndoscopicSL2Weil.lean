import Langlands.Endoscopy.Cover.EndoscopicSL2Aux
import Langlands.Endoscopy.EllipticSL2.Auxiliary
import Langlands.Endoscopy.TransferFactor.ChiEmbedding
import Langlands.GroupTheory.CocycleExtension

/-! # Relative Weil coordinates for the two comparison cochains of elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative
open scoped Classical QuadraticAlgebra

variable {F : Type} [Field F] (d : F)

local instance quadraticSmul : SMul ℤˣ (Extension d)ˣ where
  smul i a := if i = 1 then a else star a

theorem quadraticSmul_eq (i : ℤˣ) (a : (Extension d)ˣ) :
    i • a = if i = 1 then a else star a := rfl

/-- The order-two action on the kernel of the relative Weil group. -/
local instance quadraticAction : MulDistribMulAction ℤˣ (Extension d)ˣ where
  one_smul _ := by simp [quadraticSmul_eq]
  mul_smul i j a := by
    rcases Int.units_eq_one_or i with rfl | rfl <;>
      rcases Int.units_eq_one_or j with rfl | rfl <;> simp [quadraticSmul_eq]
  smul_one _ := by simp [quadraticSmul_eq]
  smul_mul i a b := by by_cases hi : i = 1 <;> simp [quadraticSmul_eq, hi, star_mul']

/-- The nontrivial lift squares to the scalar `u`. Use `u` outside the norm group. -/
def quadraticClass (u : Fˣ) : NormalizedTwoCocycle ℤˣ (Extension d)ˣ where
  toFun p := if p.1 = 1 ∨ p.2 = 1 then 1 else scalarUnits d u
  normalized := by simp
  cocycle := by
    have he : star (scalarUnits d u) = scalarUnits d u := by
      apply Units.ext
      rw [Units.coe_star, scalarUnits_val]
      ext <;> simp
    intro i j k
    rcases Int.units_eq_one_or i with rfl | rfl <;>
      rcases Int.units_eq_one_or j with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;>
      simp [quadraticSmul_eq, he]

/-- The quadratic crossed product in the convention `a jⁱ`. -/
abbrev Relative (u : Fˣ) := (quadraticClass d u).Extension

open NormalizedTwoCocycle.Extension

variable (u : Fˣ)

abbrev parity : Relative d u →* ℤˣ := projection (quadraticClass d u)
abbrev unitLift : (Extension d)ˣ →* Relative d u := inl (quadraticClass d u)
abbrev flipLift : Relative d u := sectionMap (quadraticClass d u) (-1)

/-- Galois action on the character and cocharacter coordinates. -/
def latticeSign : Representation ℤ ℤˣ ℤ where
  toFun i := (i : ℤ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc]

/-- Values on the two root stabilizers. Only the values with trivial parity enter. -/
def weilChi (χ : (Extension d)ˣ →* ℂˣ) (α : ℤ) (w : Relative d u) : ℂˣ :=
  if α = 2 then χ w.left else (χ w.left)⁻¹

/-- LS §2.5 for the symmetric orbit, evaluated on the cocharacter with coordinate one. -/
def chiValue (χ : (Extension d)ˣ →* ℂˣ) (w : Relative d u) : ℂˣ :=
  let q := parity d u
  let S : ℤ → Finset (Relative d u) := fun _ => {1}
  let p := choiceGauge q latticeSign {2} S
  chiCochain q latticeSign (LinearMap.mul ℤ ℤ) {2,-2} (weilChi d u χ) p {2} S
    (fun _ => 1) (fun _ => flipLift d u) w (ofAdd 1)

/-- The induced cocycle with first coordinate `η` on the kernel. -/
def inducedTwist (η : (Extension d)ˣ →* ℂˣ) (w : Relative d u) : ℂˣ × ℂˣ :=
  (η w.left, η (star w.left) * (if w.right = 1 then 1 else η (scalarUnits d u)))

/-- Inverse parameter obtained by comparing the auxiliary and χ-embeddings on the kernel. -/
def thirdTwo (χ η : (Extension d)ˣ →* ℂˣ) (y : (Extension d)ˣ) : ℂˣ :=
  (chiValue d u χ (unitLift d u y) * (inducedTwist d u η (unitLift d u y)).1)⁻¹

/-- The relative Weil calculation for the positive root `2`. -/
def WeilStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (u : Fˣ), u ∉ normSubgroup d → ∀ (χ η : (Extension d)ˣ →* ℂˣ), IsChi d χ →
    let q := parity d u
    let j := flipLift d u
    let r := inducedTwist d u η
    let c := chiValue d u χ
    j * j = unitLift d u (scalarUnits d u) ∧
    IsWeilChiDatum q latticeSign {2,-2} (weilChi d u χ) ∧
    IsChiChoice q latticeSign {2,-2} {2} (fun _ => {1}) (fun _ => 1) (fun _ => j) ∧
    (∀ w, c w = χ w.left ^ 2) ∧
    (∀ w v, c (w * v) = c w * (if q w = 1 then c v else (c v)⁻¹)) ∧
    (∃ hi : q.ker.index = 2, ∀ w v, r (w * v) = r w * inducedAction q.ker hi w (r v)) ∧
    (∀ y, thirdTwo d u χ η y = inverseRestriction χ (hilbertMap d y) * η⁻¹ y)

end Langlands.Endoscopy.Cover.EndoscopicSL2

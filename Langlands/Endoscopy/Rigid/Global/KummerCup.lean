import Langlands.Endoscopy.Rigid.Global.UnbalancedCup

/-! # The root differential in the finite-level cup product

The coefficient sequence for Kaletha, *Global rigid inner forms*, §3.2,
uses the power map on functions modulo constants. This module treats
the connecting cocycle and cup product for a general power map.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Filter Topology

variable {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (C : Type*) [CommGroup C] [MulDistribMulAction G C] (n : ℕ)

/-- Coefficients killed by the chosen power map. -/
def powerKernel : Subgroup C where
  carrier := {x | x ^ n = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change (x * y) ^ n = 1
    rw [mul_pow, show x ^ n = 1 from hx, show y ^ n = 1 from hy, one_mul]
  inv_mem' {x} hx := by
    change x⁻¹ ^ n = 1
    rw [inv_pow, show x ^ n = 1 from hx, inv_one]

instance : MulDistribMulAction G (powerKernel C n) where
  smul σ x := ⟨σ • x.val, by
    change (σ • x.val) ^ n = 1
    rw [← smul_pow', show x.val ^ n = 1 from x.property, smul_one]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ x.val)
  smul_one σ := Subtype.ext (smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

/-- A choice of roots on the finite quotient. Their powers form a cocycle
when the first variable acts through the ambient group. -/
structure KummerLift where
  root : Q → Q → C
  one : ∀ r, root 1 r = 1
  cocycle : ∀ (σ : G) q r, σ • (root q r ^ n) * root (π σ) (q * r) ^ n =
    root (π σ * q) r ^ n * root (π σ) q ^ n

variable {π C n}

namespace KummerLift

open Classical in
/-- A normalized right inverse of the power map. -/
def nthRoot (hs : Function.Surjective (fun x : C => x ^ n)) (x : C) : C :=
  if x = 1 then 1 else (hs x).choose

theorem nthRoot_pow (hs : Function.Surjective (fun x : C => x ^ n)) (x : C) :
    nthRoot hs x ^ n = x := by
  by_cases h : x = 1
  · simp [h, nthRoot]
  · rw [nthRoot, ite_eq_right h]
    exact (hs x).choose_spec

section

variable (π) (hs : Function.Surjective (fun x : C => x ^ n))
    (a : Q → Q → C) (ha : ∀ r, a 1 r = 1)
    (hc : ∀ (σ : G) q r, σ • a q r * a (π σ) (q * r) = a (π σ * q) r * a (π σ) q)

/-- Choose roots of a finite two-cocycle when the power map is surjective. -/
def ofSurjective : KummerLift π C n where
  root q r := nthRoot hs (a q r)
  one r := by simp [ha, nthRoot]
  cocycle σ q r := by simp only [nthRoot_pow, hc]

theorem ofSurjective_pow (q r : Q) : (ofSurjective π hs a ha hc).root q r ^ n = a q r :=
  nthRoot_pow hs _

end

variable (d : KummerLift π C n)

/-- The differential of the roots, with its last two arguments in `Q`. -/
def delta (σ : G) (q r : Q) : powerKernel C n :=
  ⟨(σ • d.root q r) * d.root (π σ) (q * r) / (d.root (π σ * q) r * d.root (π σ) q), by
    change _ ^ n = (1 : C)
    rw [div_pow, mul_pow, mul_pow, ← smul_pow', d.cocycle, div_eq_one]⟩

theorem delta_one (r : Q) : d.delta 1 1 r = 1 := by
  apply Subtype.ext
  simp [delta, d.one]

theorem delta_cocycle (σ τ : G) (q r : Q) :
    σ • d.delta τ q r * d.delta σ (π τ * q) r * d.delta σ (π τ) q =
      d.delta (σ * τ) q r * d.delta σ (π τ) (q * r) := by
  apply Subtype.ext
  change σ • (d.delta τ q r).val * (d.delta σ (π τ * q) r).val * (d.delta σ (π τ) q).val =
    (d.delta (σ * τ) q r).val * (d.delta σ (π τ) (q * r)).val
  simp only [delta, smul_div', smul_mul', map_mul, mul_smul, mul_assoc]
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

variable {B : Type*} [CommGroup B] [MulDistribMulAction G B] [Fintype Q]
    (P : CupPairing π (powerKernel C n) B)

/-- Cup the Kummer connecting cocycle with the chosen degree minus one cycle. -/
def cup : NormalizedTwoCocycle G B := P.cocycle d.delta d.delta_cocycle d.delta_one

variable [TopologicalSpace G] [TopologicalSpace B]

omit [Fintype Q] in
theorem locallyConstant_delta (hπ : IsLocallyConstant π)
    (hC : ∀ x : C, IsLocallyConstant fun σ : G => σ • x) (q r : Q) :
    IsLocallyConstant (fun σ => d.delta σ q r) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  filter_upwards [hπ.eventually_eq σ, (hC (d.root q r)).eventually_eq σ] with τ h₁ h₂
  apply Subtype.ext
  simp only [delta, h₁, h₂]

theorem continuous_cup (hπ : IsLocallyConstant π)
    (hC : ∀ x : C, IsLocallyConstant fun σ : G => σ • x) : Continuous (d.cup P) :=
  P.continuous_cup hπ d.delta (d.locallyConstant_delta hπ hC)

end KummerLift

end Langlands.Endoscopy.Rigid.Global

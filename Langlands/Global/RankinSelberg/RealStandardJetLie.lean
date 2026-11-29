import Langlands.Global.RankinSelberg.RealStandardExponentAction
import Langlands.Representation.Archimedean.RealCompactExponentFamily
import Langlands.Representation.Archimedean.SmoothDerivativeTopology

/-! # Lie operators on actual real standard Banach jets -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open BanachJetActions DerivativeSmoothVectors RealExponentDeformation
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

variable {n : ℕ}

local notation "G" => Langlands.GeneralLinear n ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation "I" => matrixModel ℝ n
local notation "Cₖ" => C(K, ℂ)
local notation:max "E" ds:max => Carrier n ds
local notation:max "R" ds:max => representation (n := n) ds

private local instance (ds : List RealBlock) : NormedAddCommGroup (E ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (ds : List RealBlock) : NormedSpace ℂ (E ds) :=
  (closureSubmodule (n := n) ds).normedSpace

/-- The compact Banach value of an algebraic vector of a real standard module. -/
def compactFiniteValue (ds : List RealBlock) : KF n ds →ₗ[ℂ] E ds :=
  (embed ds).comp (Submodule.inclusion inf_le_left)

@[simp]
theorem compactFiniteValue_apply (ds : List RealBlock) (f : KF n ds) (k : K) :
    (compactFiniteValue ds f).val k = f.val (Unitary.toUnits k) := rfl

private theorem exponentLogProfile_apply_unitary (a : Fin n → ℂ) (u k : K) :
    exponentLogProfile a (Unitary.toUnits u) k = 0 := by
  let g : G := Unitary.toUnits k * Unitary.toUnits u
  have hg : g ∈ unitaryCompact ℝ n := (unitaryCompact ℝ n).mul_mem k.2 u.2
  have hgram (j : ℕ) : GramFormula.gram j (g : M) = 1 := by
    have h := GramFormula.gram_mul (b := (1 : M)) Matrix.blockTriangular_one
      (GramFormula.mul_transpose_eq_one_of_mem hg) j
    simpa [GramFormula.diagonalTail, Matrix.one_apply_eq] using h
  change (∑ l : Fin n, a l * ((↑(Real.log (GramFormula.gram l.val (g : M))) -
    ↑(Real.log (GramFormula.gram (l.val + 1) (g : M)))) / 2)) = 0
  simp [hgram]

private theorem hasDerivAt_orbit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : G →* (H →L[ℂ] H)) (X : M) (x : DerivativeSmoothVectors I S) :
    HasDerivAt (fun t : ℝ => S (matrixExpUnit n (t • X)) (toSmooth I S x).val)
      (derivativeCLM I S [X] x) 0 := by
  let v := toSmooth I S x
  let L := mfderiv I 𝓘(ℝ, H) (orbitMap S v.val) 1
  have h : HasMFDerivAt I 𝓘(ℝ, H) (orbitMap S v.val) (matrixExpUnit n ((0 : ℝ) • X)) L := by
    rw [zero_smul, matrixExpUnit_zero]
    exact (v.property.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := HasMFDerivAt.comp (f := fun t : ℝ => matrixExpUnit n (t • X)) 0 h
    (hasMFDerivAt_matrixExpUnit_smul n X)
  rw [hasMFDerivAt_iff_hasFDerivAt] at hd
  have hL : (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight X)) 1 = L X := by simp
  exact hd.hasDerivAt.congr_deriv hL

variable {ds es : List RealBlock} {a : Fin n → ℂ}
variable (ρ : Langlands.GeneralLinear n ℝ → ℕ → Carrier n ds →L[ℂ] Carrier n ds)

/-- The Taylor coefficients obtained by multiplying the original compact
action by the exponential of the logarithmic Gram profile. -/
def IsExponentCoefficient (a : Fin n → ℂ) : Prop :=
  ∀ (g : G) (d : ℕ) (v : E ds) (k : K),
    (ρ g d v).val k = ((d.factorial : ℂ)⁻¹) *
      (exponentLogProfile a g k ^ d * (R ds g v).val k)

private theorem hasDerivAt_coefficient_eval (h₁ : IsExponentShift n ds es a 1)
    (hρ : IsExponentCoefficient ρ a) (X : M) (f : KF n ds) (k : K) (d : ℕ) :
    HasDerivAt (fun t : ℝ => (ρ (matrixExpUnit n (t • X)) d (compactFiniteValue ds f)).val k)
      ((compactFiniteValue ds
        (if d = 0 then realStandardLie n ds (1 ⊗ₜ X) f
          else if d = 1 then lieIncrement h₁ X f else 0)).val k) 0 := by
  let γ (t : ℝ) := matrixExpUnit n (t • X)
  let l (t : ℝ) := exponentLogProfile a (γ t) k
  let u (t : ℝ) := f.val (Unitary.toUnits k * γ t)
  let v := compactFiniteValue ds f
  have h₀ : l 0 = 0 := by
    change exponentLogProfile a (matrixExpUnit n ((0 : ℝ) • X)) k = 0
    rw [zero_smul, matrixExpUnit_zero]
    exact exponentLogProfile_apply_unitary a 1 k
  have hl : HasDerivAt l (deriv l 0) 0 := by
    let p : Cₖ →L[ℝ] ℂ := (ContinuousMap.evalCLM ℂ k).restrictScalars ℝ
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ l :=
      p.contMDiff.comp ((contMDiff_exponentLogProfile a).comp (contMDiff_matrixExpUnit_smul n X))
    exact (hs.contDiff.contDiffAt.differentiableAt (by simp)).hasDerivAt
  let B := realStandardLie n ds (1 ⊗ₜ X) f
  have hu : HasDerivAt u (B.val (Unitary.toUnits k)) 0 := by
    have hB : B.val = rightDerivative I X f := realStandardLie_one_tmul_apply_coe n ds X f
    rw [hB]
    exact hasDerivAt_mul_matrixExpUnit_smul
      ((contMDiff_of_mem_realStandardModule f.2.1).of_le (by simp)) (Unitary.toUnits k) X
  have hbase (t : ℝ) : (R ds (γ t) v).val k = u t := by
    change (R ds (γ t) (embed ds ⟨f.val, f.2.1⟩)).val k = _
    rw [representation_embed]
    rfl
  suffices h : HasDerivAt (fun t : ℝ => ((d.factorial : ℂ)⁻¹) * (l t ^ d * u t))
      (if d = 0 then B.val (Unitary.toUnits k)
        else if d = 1 then (lieIncrement h₁ X f).val (Unitary.toUnits k) else 0) 0 by
    convert h using 1
    · funext t
      rw [hρ, hbase]
    · simp only [compactFiniteValue_apply]
      split_ifs <;> rfl
  rcases d with _ | _ | d
  · simpa using hu
  · let f' := h₁.compactEquiv f
    let U := realStandardLie n es (1 ⊗ₜ X) f'
    have hU : HasDerivAt (fun t : ℝ => f'.val (Unitary.toUnits k * γ t))
        (U.val (Unitary.toUnits k)) 0 := by
      have hU : U.val = rightDerivative I X f' :=
        realStandardLie_one_tmul_apply_coe n es X f'
      rw [hU]
      exact hasDerivAt_mul_matrixExpUnit_smul
        ((contMDiff_of_mem_realStandardModule f'.2.1).of_le (by simp)) (Unitary.toUnits k) X
    have hval : (compactFiniteValue es f').val = v.val := by
      ext x
      exact compactEquiv_eqOn h₁.rank h₁.rank' h₁.forward h₁.backward f
        (show Unitary.toUnits x ∈ unitaryCompact ℝ n from x.2)
    have hext : extensionOfProfile es (compactFiniteValue es f').val = f'.val :=
      extensionOfProfile_restriction es ⟨f'.val, f'.2.1⟩
    have hfun (t : ℝ) :
        f'.val (Unitary.toUnits k * γ t) = Complex.exp (l t) * u t := by
      rw [← hext, hval, (realStandardExponentProfile n a).2 ds es 1 h₁.exponent, one_mul]
      exact congrArg (Complex.exp (l t) * ·) (hbase t)
    have he : U.val (Unitary.toUnits k) = deriv l 0 * u 0 + B.val (Unitary.toUnits k) := by
      have hed := hl.cexp.mul hu
      change HasDerivAt (fun t : ℝ => Complex.exp (l t) * u t) _ 0 at hed
      rw [show (fun t : ℝ => f'.val (Unitary.toUnits k * γ t)) =
        (fun t : ℝ => Complex.exp (l t) * u t) from funext hfun] at hU
      exact hU.unique (by simpa [h₀, add_comm] using hed)
    have hinc : (lieIncrement h₁ X f).val (Unitary.toUnits k) = deriv l 0 * u 0 := by
      have hb : (h₁.compactEquiv.symm U).val (Unitary.toUnits k) = U.val (Unitary.toUnits k) :=
        compactEquiv_symm_eqOn h₁.rank h₁.rank' h₁.forward h₁.backward U
        (show Unitary.toUnits k ∈ unitaryCompact ℝ n from k.2)
      change (h₁.compactEquiv.symm U).val (Unitary.toUnits k) - B.val (Unitary.toUnits k) = _
      rw [hb, he, add_sub_cancel_right]
    simp only [↓reduceIte, hinc]
    have h := hl.mul hu
    change HasDerivAt (fun t : ℝ => l t * u t) _ 0 at h
    simpa [h₀] using h
  · have hp := hl.pow (d + 2)
    have hPow : HasDerivAt (fun t => l t ^ (d + 2)) 0 0 := by
      convert hp using 1
      simp [h₀]
    have hm := ((hPow.mul hu).const_mul ((Nat.factorial (d + 2) : ℂ)⁻¹))
    simpa [h₀, zero_pow (by omega : d + 2 ≠ 0)] using hm

variable {m : ℕ}

/-- On each coordinate of a genuine smooth jet of compact-finite vectors, the
real Lie action has the original coefficient and one shifted affine increment. -/
theorem jetLie_apply_compactFinite
    (h₁ : IsExponentShift n ds es a 1) (hρ : IsExponentCoefficient ρ a)
    (hact : IsCoefficientAction ρ) (f : Fin m → KF n ds)
    (x : DerivativeSmoothVectors I (jetRepresentation ρ m hact))
    (hx : ∀ i : Fin m, (toSmooth I (jetRepresentation ρ m hact) x).val i =
      compactFiniteValue ds (f i))
    (X : M) (i : Fin m) :
    derivativeCLM I (jetRepresentation ρ m hact) [X] x i =
      compactFiniteValue ds
        (realStandardLie n ds (1 ⊗ₜ X) (f i) +
          ∑ j : Fin m, if j.val + 1 = i.val then lieIncrement h₁ X (f j) else 0) := by
  let p : (Fin m → E ds) →L[ℂ] E ds := ContinuousLinearMap.proj i
  apply Subtype.ext
  ext k
  let L : (Fin m → E ds) →L[ℝ] ℂ :=
    (((ContinuousMap.evalCLM ℂ k).comp (closureSubmodule (n := n) ds).subtypeL).comp p).restrictScalars ℝ
  let S : G →* ((Fin m → E ds) →L[ℂ] (Fin m → E ds)) := jetRepresentation ρ m hact
  let v : Fin m → E ds := (toSmooth I S x).val
  let γ (t : ℝ) := matrixExpUnit n (t • X)
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_orbit S X x)
  change HasDerivAt (fun t : ℝ => (S (γ t) v i).val k)
    ((derivativeCLM I S [X] x i).val k) 0 at hd
  apply hd.unique
  let e : KF n ds →ₗ[ℂ] ℂ :=
    (ContinuousMap.evalCLM ℂ k).toLinearMap.comp
      ((closureSubmodule (n := n) ds).subtype.comp (compactFiniteValue ds))
  let D j := if j = i then realStandardLie n ds (1 ⊗ₜ X) (f j) else 0
  let N (j : Fin m) := if j.val + 1 = i.val then lieIncrement h₁ X (f j) else 0
  have hv (j : Fin m) : v j = compactFiniteValue ds (f j) := hx j
  have hs (t : ℝ) : (S (γ t) v i).val k =
      ∑ j : Fin m, if j.val ≤ i.val then (ρ (γ t) (i.val - j.val) (compactFiniteValue ds (f j))).val k
        else 0 := by
    rw [show S (γ t) v i = _ from jetRepresentation_apply ρ hact (γ t) v i]
    change ((ContinuousMap.evalCLM ℂ k).comp (closureSubmodule (n := n) ds).subtypeL) _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hv]
  have hder (j : Fin m) : HasDerivAt
      (fun t : ℝ => if j.val ≤ i.val then
        (ρ (γ t) (i.val - j.val) (compactFiniteValue ds (f j))).val k else 0)
      (e (D j + N j)) 0 := by
    by_cases hji : j.val ≤ i.val
    · have h := hasDerivAt_coefficient_eval ρ h₁ hρ X (f j) k (i.val - j.val)
      have hz : i.val - j.val = 0 ↔ j = i :=
        ⟨fun h => Fin.ext (by omega), fun h => by simp [h]⟩
      have ho : i.val - j.val = 1 ↔ j.val + 1 = i.val := by omega
      simp only [hji, ↓reduceIte]
      simp only [hz, ho] at h
      by_cases hj : j = i
      · have hne : j.val + 1 ≠ i.val := by rw [hj]; omega
        simpa [D, N, hj, hne, e] using h
      · by_cases hj' : j.val + 1 = i.val <;> simpa [D, N, hj, hj', e] using h
    · have hne : j ≠ i := fun h => hji (by rw [h])
      have hne' : j.val + 1 ≠ i.val := by omega
      simpa [hji, D, N, hne, hne'] using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ)))
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hder j
  rw [← funext hs] at h
  rw [← map_sum, Finset.sum_add_distrib] at h
  simpa [D, N, e, Finset.sum_ite_eq'] using h

/-- Compact translations act on an exponent jet by the original coordinatewise actions. -/
theorem jet_apply_unitary (hρ : IsExponentCoefficient ρ a) (hact : IsCoefficientAction ρ)
    (u : K) (x : Fin m → E ds) (i : Fin m) :
    jetRepresentation ρ m hact (Unitary.toUnits u) x i = R ds (Unitary.toUnits u) (x i) := by
  have hcoeff (d : ℕ) (v : E ds) :
      ρ (Unitary.toUnits u) d v = if d = 0 then R ds (Unitary.toUnits u) v else 0 := by
    apply Subtype.ext
    ext k
    rw [hρ, exponentLogProfile_apply_unitary]
    by_cases hd : d = 0 <;> simp [hd, zero_pow]
  rw [jetRepresentation_apply]
  have hterm (j : Fin m) :
      (if j.val ≤ i.val then ρ (Unitary.toUnits u) (i.val - j.val) (x j) else 0) =
        if j = i then (R ds (Unitary.toUnits u)) (x i) else 0 := by
    by_cases hj : j = i
    · subst j
      simp [hcoeff]
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases hle : j.val ≤ i.val
      · have hpos : i.val - j.val ≠ 0 := by omega
        simp [hle, hcoeff, hpos, hj]
      · simp [hle, hj]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The compact action and real Lie action on the actual exponent jets. -/
def RealStandardJetLieStatement : Prop :=
  ∀ (n : ℕ) (ds es : List RealBlock) (a : Fin n → ℂ)
    (ρ : Langlands.GeneralLinear n ℝ → ℕ → Carrier n ds →L[ℂ] Carrier n ds),
    IsExponentCoefficient ρ a → ∀ (hact : IsCoefficientAction ρ) (m : ℕ),
    (∀ (u : Matrix.unitaryGroup (Fin n) ℝ) (x : Fin m → Carrier n ds) (i : Fin m),
      jetRepresentation ρ m hact (Unitary.toUnits u) x i =
        representation ds (Unitary.toUnits u) (x i)) ∧
    ∀ (h₁ : IsExponentShift n ds es a 1) (f : Fin m → KF n ds)
      (x : DerivativeSmoothVectors (matrixModel ℝ n) (jetRepresentation ρ m hact)),
      (∀ i : Fin m, (toSmooth (matrixModel ℝ n) (jetRepresentation ρ m hact) x).val i =
        compactFiniteValue ds (f i)) →
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) (i : Fin m),
        derivativeCLM (matrixModel ℝ n) (jetRepresentation ρ m hact) [X] x i =
          compactFiniteValue ds
            (realStandardLie n ds (1 ⊗ₜ X) (f i) +
              ∑ j : Fin m, if j.val + 1 = i.val then lieIncrement h₁ X (f j) else 0)

theorem realStandardJetLie : RealStandardJetLieStatement :=
  fun _ _ _ _ ρ hρ hact _ =>
    ⟨jet_apply_unitary ρ hρ hact, fun h₁ => jetLie_apply_compactFinite ρ h₁ hρ hact⟩

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

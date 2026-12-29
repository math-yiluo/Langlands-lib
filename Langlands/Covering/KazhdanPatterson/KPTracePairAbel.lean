import Langlands.Covering.KazhdanPatterson.KPTracePairQuotient
import Langlands.Covering.KazhdanPatterson.KPTraceAbelTwo

/-! # Recovering the rank two Abel identity from split orbital integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear BaseChange TraceFormula QuotientIntegration JacquetLanglands
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal.RealIwasawa RealTriangularLift KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "G" => GeneralLinear 2 ℝ
local notation "A" => (Fin 2 → ℝ)
local notation "N" => (upperUnipotent 2 ℝ)
local notation "O" => Matrix.unitaryGroup (Fin 2) ℝ
local notation "W[" x "]" => Real.sqrt ‖weylDiscriminant x‖

variable {E : Type} [Group E] [TopologicalSpace E] [T2Space E]

section Continuity
variable {m : ℕ}

theorem RealTriangularLift.continuous_integral_entry (D : RealTriangularLift m E)
    {F : E → ℂ} (hf : Continuous F) (hk : HasCompactSupport F) :
    Continuous (fun t => ∫ z, F (D.entry t z)) := by
  let : MeasurableSpace (upperUnipotent m ℝ) := borel _
  have : BorelSpace (upperUnipotent m ℝ) := ⟨rfl⟩
  let : SecondCountableTopology (upperUnipotent m ℝ) :=
    (upperEntryCoordinates m (K := ℝ)).secondCountableTopology
  let K := Prod.snd '' (D.lift ⁻¹' tsupport F)
  have hK : IsCompact K := ((D.isClosedEmbedding_lift.isCompact_preimage hk.isCompact).image
    continuous_snd)
  have he (t : Fin m → ℝ) : (∫ z, F (D.entry t z)) = (rowWeight t : ℂ) *
      (∫ n in K, F (D.lift (t,n)) ∂realUnipotentVolume) := by
    rw [← D.abel_eq_integral_entry, abel, average]
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro n hn
    by_contra h
    exact hn ⟨(t,n),subset_tsupport F h,rfl⟩
  simp_rw [he]
  refine Continuous.mul ?_ (continuous_parametric_integral_of_continuous
    (f := fun t n => F (D.lift (t,n))) (hf.comp D.continuous_lift) hK)
  unfold rowWeight
  fun_prop

end Continuity

private theorem log_diagonal_dense (S : Finset ℝ) {f g : A → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y : ℝ, x ≠ y → Real.exp x ∉ S → Real.exp y ∉ S →
      f ![x,y] = g ![x,y]) : f = g := by
  let T := Real.exp ⁻¹' (S : Set ℝ)
  have hT : T.Finite := S.finite_toSet.preimage Real.exp_injective.injOn
  have hc (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
      Continuous fun t => ![a t,b t] := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have he (x y : ℝ) : f ![x,y] = g ![x,y] := by
    have cx := hc id (fun _ => y) continuous_id continuous_const
    refine congrFun (Continuous.ext_on (dense_univ.sdiff_finite hT)
      (hf.comp cx) (hg.comp cx) ?_) x
    intro a ha
    have cy := hc (fun _ => a) id continuous_const continuous_id
    refine congrFun (Continuous.ext_on (dense_univ.sdiff_finite (hT.insert a))
      (hf.comp cy) (hg.comp cy) ?_) y
    intro b hb
    exact h a b (fun e => hb.2 (Or.inl e.symm)) ha.2 (fun he' => hb.2 (Or.inr he'))
  funext t
  have ht : ![t 0,t 1] = t := by funext i; fin_cases i <;> rfl
  exact ht ▸ he (t 0) (t 1)

variable {C : RealSpinCover 2 E} {f : C_c(G,ℂ)} {u : E → ℂ} {H : G → ℂ}

private theorem pair_split_lift (σ : PolarSection C.proj) (a : Fin 2 → ℝˣ)
    (t : A) (ht : ∀ i, Real.exp (t i) = (a i : ℝ)) (n : N) :
    σ.lift ((n.val⁻¹ * diagonalUnits a * n.val) ^ 2) =
      C.lift ((2 : ℝ) • t,realSplitDisplacement (a ^ 2) n) := by
  have he : torus ((2 : ℝ) • t) = diagonalUnits (a ^ 2) := by
    apply Units.ext
    rw [torus_val, diagonalUnits_val]
    congr 1
    funext i
    simp only [two_smul, Pi.add_apply, Real.exp_add, ht, Pi.pow_apply,
      sq, Units.val_mul]
  rw [C.lift_eq_principal σ _, C.proj_lift, he, realSplitDisplacement_val, map_pow]
  congr 1
  simp only [sq]
  group

private theorem pair_split_abel (σ : PolarSection C.proj) (hu : Continuous u)
    (hf : ∀ (k : O) (x : G), f ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = f x)
    (hH : Continuous H)
    (ho : ∀ (k : O) (x : G), H ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = H x)
    (hp : ∀ x : G, 0 < x.val.det → 0 < x.val.trace → H x = u (σ.lift (x ^ 2)))
    (a : Fin 2 → ℝˣ) (ha : Function.Injective a) (t : A)
    (ht : ∀ i, Real.exp (t i) = (a i : ℝ)) (ν : RealOrbitMeasure (diagonalUnits a))
    (h : W[diagonalUnits a] • orbitalIntegral (diagonalUnits a) ν.μ f =
      W[(diagonalUnits a) ^ 2] • orbitalIntegral (diagonalUnits a) ν.μ H) :
    (detFactor t : ℂ) * (∫ z, f ((linear 2).entry t z)) =
      ∫ z, u (C.entry ((2 : ℝ) • t) z) := by
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have hpos (i) : 0 < (a i : ℝ) := ht i ▸ Real.exp_pos _
  have ha' : Function.Injective (a ^ 2) := by
    intro i j h'
    apply ha
    apply Units.ext
    have he := congrArg Units.val h'
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val] at he
    nlinarith [hpos i,hpos j]
  obtain ⟨b,hb,hO⟩ := integral_realSplitOrbit a ha ν.μ ν.nonzero ν.invariant
  have hl : Continuous fun n : N => f (diagonalUnits a * n.val) :=
    f.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hr : Continuous fun n : N => u (C.lift ((2 : ℝ) • t,n)) :=
    hu.comp (C.continuous_lift.comp (continuous_const.prodMk continuous_id))
  have hlin (n : N) : n.val⁻¹ * diagonalUnits a * n.val =
      diagonalUnits a * (realSplitDisplacement a n).val := by
    rw [realSplitDisplacement_val]
    group
  have hcov (n : N) : H (n.val⁻¹ * diagonalUnits a * n.val) =
      u (C.lift ((2 : ℝ) • t,realSplitDisplacement (a ^ 2) n)) := by
    rw [← pair_split_lift σ a t ht, hp]
    · rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
        ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one,
        one_mul, diagonalUnits_val, Matrix.det_diagonal, Fin.prod_univ_two]
      exact mul_pos (hpos 0) (hpos 1)
    · rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul,
        mul_inv_cancel, Units.val_one, one_mul, diagonalUnits_val, Matrix.trace_fin_two,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact add_pos (hpos 0) (hpos 1)
  rw [hO f f.continuous hf, hO _ hH ho, ← map_pow, smul_comm _ b,
    smul_comm (Real.sqrt _) b, smul_right_inj hb.ne'] at h
  simp_rw [hcov, hlin] at h
  rw [integral_realSplitDisplacement a ha realUnipotentVolume hl,
    integral_realSplitDisplacement (a ^ 2) ha' realUnipotentVolume hr] at h
  have he : torus t = diagonalUnits a := by
    apply Units.ext
    rw [torus_val, diagonalUnits_val]
    exact congrArg Matrix.diagonal (funext ht)
  have ht₁ (i) : Real.exp (t i) = |(a i : ℝ)| := (ht i).trans (abs_of_pos (hpos i)).symm
  have ht₂ (i) : Real.exp (((2 : ℝ) • t) i) = |((a ^ 2) i : ℝ)| := by
    rw [two_smul, Pi.add_apply, Real.exp_add, ht₁, Pi.pow_apply, Units.val_pow_eq_pow_val,
      abs_pow, sq]
  rw [← abel_eq_integral_entry, ← abel_eq_integral_entry, abel, abel,
    ← realSplitModulus_mul_detFactor a t ht₁, ← realSplitModulus_mul_detFactor (a ^ 2) _ ht₂,
    two_smul, detFactor_add, ← two_smul ℝ t]
  simp only [RealTriangularLift.average, linear, he, Complex.ofReal_mul]
  rw [Complex.real_smul, Complex.real_smul] at h
  linear_combination (detFactor t : ℂ) ^ 2 * h

/-- Split matching can be tested off a finite set of positive eigenvalues.
The function `H` agrees with evaluation on the principal lift of the square
where the determinant and trace are both positive. -/
theorem RealSpinCover.isAbelPair_of_pair_split (σ : PolarSection C.proj)
    (hl : ∀ k : unitaryCompact ℝ 2, ∀ x, f (k.val * x) = f x)
    (hr : ∀ k : unitaryCompact ℝ 2, ∀ x, f (x * k.val) = f x)
    (hu : Continuous u) (hk : HasCompactSupport u) (hu' : C.IsPositiveSpinRadial u)
    (hH : Continuous H)
    (ho : ∀ (k : O) (x : G), H ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = H x)
    (hp : ∀ x : G, 0 < x.val.det → 0 < x.val.trace → H x = u (σ.lift (x ^ 2)))
    (S : Finset ℝ)
    (hs : ∀ a b : ℝˣ, 0 < (a : ℝ) → 0 < (b : ℝ) → a ≠ b → (a : ℝ) ∉ S → (b : ℝ) ∉ S →
      let v := triangle a b 0
      ∃ ν : RealOrbitMeasure v, W[v] • orbitalIntegral v ν.μ f =
        W[v ^ 2] • orbitalIntegral v ν.μ H) : C.IsAbelPair f u := by
  refine ⟨hl,hr,hu,hk,hu',?_⟩
  have hf (k : O) (x : G) : f ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = f x :=
    (hr ⟨Unitary.toUnits k,k.property⟩ _).trans
      (hl (⟨Unitary.toUnits k,k.property⟩ : unitaryCompact ℝ 2)⁻¹ x)
  have hc : Continuous fun t : A => (detFactor t : ℂ) := by unfold detFactor; fun_prop
  apply congrFun
  refine log_diagonal_dense S
    (hc.mul ((linear 2).continuous_integral_entry f.continuous f.hasCompactSupport))
    ((C.continuous_integral_entry hu hk).comp (continuous_id.const_smul (2 : ℝ))) ?_
  intro x y hxy hx hy
  let a := Units.mk0 (Real.exp x) (Real.exp_pos _).ne'
  let b := Units.mk0 (Real.exp y) (Real.exp_pos _).ne'
  have hab : a ≠ b := fun h => hxy (Real.exp_injective (congrArg Units.val h))
  have hi : Function.Injective ![a,b] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
    · rfl
  have ht (i : Fin 2) : Real.exp (![x,y] i) = (![a,b] i : ℝ) := by fin_cases i <;> rfl
  have hm := hs a b (Real.exp_pos _) (Real.exp_pos _) hab hx hy
  dsimp only at hm
  rw [triangle_zero_diag] at hm
  obtain ⟨ν,hν⟩ := hm
  exact pair_split_abel σ hu hf hH ho hp _ hi _ ht ν hν

end Langlands.KazhdanPatterson

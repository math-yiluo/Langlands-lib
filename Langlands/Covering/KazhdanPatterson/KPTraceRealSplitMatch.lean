import Langlands.Covering.KazhdanPatterson.KPTraceRealSplitOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceSplitSquare
import Langlands.Covering.KazhdanPatterson.KPTraceSpinOrbitalIdentity
import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.BaseChange.WeylDiscriminantEigenvalues

/-! # Spin orbital matching at split real elements -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open GeneralLinear KTheory NumberField WeilHilbertSymbol BaseChange TraceFormula QuotientIntegration
open JacquetLanglands _root_.MeasureTheory _root_.MeasureTheory.Measure
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val)
open scoped Classical CompactlySupported Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction realSpinKPTopology realSpinKP_isTopologicalGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open Langlands.Global.RankinSelbergGlobal.RealIwasawa RealTriangularLift
open Langlands.Archimedean (unitaryCompact)
open NormalizedTwoCocycle.Extension (projection)

variable {m : ℕ} {c : ℤ}
local notation "G" => GeneralLinear m ℝ
local notation "N" => (upperUnipotent m ℝ)
local notation "O" => Matrix.unitaryGroup (Fin m) ℝ
local notation "D" => (realSpinKPModel m c)

/-- The Weyl weighted orbital integral identity at one real element and one
sign, for every regular right invariant quotient measure. -/
def RealSpinMatchAt (c : ℤ) (f : C_c(G,ℂ)) (u : (realSpinKPCocycle m c).Extension → ℂ)
    (x : G) (b : ℤˣ) : Prop :=
  ∀ ν : Measure (LeftQuotient (glCentralizer x)), ν.Regular →
    (∀ y, MeasurePreserving (rightTranslate _ y) ν ν) →
    (Real.sqrt ‖weylDiscriminant x‖ : ℂ) * orbitalIntegral x ν f =
      (Real.sqrt ‖weylDiscriminant (x ^ 2)‖ : ℂ) *
        orbitalIntegral x ν (u ∘ realSignedSquare c b)

variable {f : C_c(GeneralLinear m ℝ,ℂ)} {u : (realSpinKPCocycle m c).Extension → ℂ}

theorem RealSpinMatchAt.of_conj {x : G} {b : ℤˣ} (g : G)
    (h : RealSpinMatchAt c f u (g⁻¹ * x * g) b) : RealSpinMatchAt c f u x b := by
  intro ν hν hi
  let H := glCentralizer (g⁻¹ * x * g)
  let e : LeftQuotient (glCentralizer x) ≃ₜ LeftQuotient H :=
    twistedOrbitQuotientConj (MonoidHom.id G) x g
  have hi' (y : G) : MeasurePreserving (rightTranslate H y) (ν.map e) (ν.map e) := by
    have he : rightTranslate H y ∘ e = e ∘ rightTranslate (glCentralizer x) y := by
      funext q
      induction q using Quotient.inductionOn with
      | h a =>
        change leftQuotientMap H (g⁻¹ * a * y) = leftQuotientMap H (g⁻¹ * (a * y))
        rw [mul_assoc g⁻¹ a y]
    refine ⟨(rightTranslate _ y).measurable, ?_⟩
    rw [Measure.map_map (rightTranslate _ y).measurable e.measurable, he,
      ← Measure.map_map e.measurable (hi y).measurable, (hi y).map_eq]
  have h' := h (ν.map e) (Measure.Regular.map e) hi'
  have horb (F : G → ℂ) : orbitalIntegral (g⁻¹ * x * g) (ν.map e) F = orbitalIntegral x ν F :=
    (twistedOrbitalIntegral_map_conj (MonoidHom.id G) x g ν F).2
  have hw (z : G) : weylDiscriminant (g⁻¹ * z * g) = weylDiscriminant z := by
    simpa only [inv_inv] using weylDiscriminant_conj g⁻¹ z
  rw [horb, horb, hw, show (g⁻¹ * x * g) ^ 2 = g⁻¹ * x ^ 2 * g by
    simp only [sq, mul_assoc, mul_inv_cancel_left], hw] at h'
  exact h'

theorem realSignedSquare_conj_inv (c : ℤ) (b : ℤˣ) (y : (realSpinKPCocycle m c).Extension)
    (x : G) : realSignedSquare c b (((realSpinKPModel m c).proj y)⁻¹ * x *
      (realSpinKPModel m c).proj y) = y⁻¹ * realSignedSquare c b x * y := by
  rw [realSpinKPModel_proj]
  simpa only [map_inv, inv_inv] using realSignedSquare_conj c b y⁻¹ x

theorem RealSpinCover.IsAbelPair.orthogonal_conj (h : (D).IsAbelPair f u) (k : O) (x : G) :
    f ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) = f x := by
  exact (h.2.1 ⟨Unitary.toUnits k,k.property⟩ _).trans
    (h.1 (⟨Unitary.toUnits k,k.property⟩ : unitaryCompact ℝ m)⁻¹ x)

theorem RealSpinCover.IsAbelPair.signed_orthogonal_conj [NeZero m]
    (h : (D).IsAbelPair f u) (b : ℤˣ) (k : O) (x : G) :
    (u ∘ realSignedSquare c b) ((Unitary.toUnits k)⁻¹ * x * Unitary.toUnits k) =
      (u ∘ realSignedSquare c b) x := by
  obtain ⟨y,hy⟩ := (D).surjective (Unitary.toUnits k)
  have hk : y ∈ (D).orthogonal := by
    change (D).proj y ∈ unitaryCompact ℝ m
    rw [hy]
    exact k.property
  rw [Function.comp_apply, Function.comp_apply, ← hy, realSignedSquare_conj_inv,
    mul_assoc, (D).radial_orthogonal h.2.2.2.2.1.radial ((D).orthogonal.inv_mem hk),
    mul_inv_cancel_right]

theorem realSignedSquare_split_orbit (c : ℤ) (a : Fin m → ℝˣ) (t : Fin m → ℝ)
    (ht : ∀ i, Real.exp (t i) = |(a i : ℝ)|) (v : N) :
    realSignedSquare c (kpTraceSplitSign a) (v.val⁻¹ * diagonalUnits a * v.val) =
      (realSpinKPModel m c).lift ((2 : ℝ) • t, realSplitDisplacement (a ^ 2) v) := by
  let C := realSpinKPModel m c
  have hs := realSignedSquare_split c a t ht
  have hd : torus ((2 : ℝ) • t) = diagonalUnits (a ^ 2) := by
    have he := congrArg C.proj hs
    rw [C.proj_lift, Subgroup.coe_one, mul_one, show C.proj = projection (realSpinKPCocycle m c)
      from realSpinKPModel_proj m c, projection_realSignedSquare, ← map_pow] at he
    exact he.symm
  have hv : C.proj (C.lift (0,v)) = v.val := by rw [C.proj_lift, Langlands.Global.RankinSelbergGlobal.RealIwasawa.torus_zero, one_mul]
  have he := realSignedSquare_conj_inv c (kpTraceSplitSign a) (C.lift (0,v)) (diagonalUnits a)
  rw [hv, hs] at he
  rw [he, mul_assoc, inv_mul_eq_iff_eq_mul, C.lift_mul, C.lift_mul]
  simp only [add_zero, zero_add, conjTorus_one, one_mul]
  congr 2
  apply Subtype.ext
  change v.val = torus (-((2 : ℝ) • t)) * v.val * torus (- -((2 : ℝ) • t)) *
    (realSplitDisplacement (a ^ 2) v).val
  rw [neg_neg, Langlands.Global.RankinSelbergGlobal.RealIwasawa.torus_neg, hd, realSplitDisplacement_val]
  group

theorem RealSpinCover.IsAbelPair.match_diagonal [NeZero m] (h : (D).IsAbelPair f u)
    (a : Fin m → ℝˣ) (ha : Function.Injective (a ^ 2)) :
    RealSpinMatchAt c f u (diagonalUnits a) (kpTraceSplitSign a) := by
  intro ν hν hi
  by_cases hn : ν = 0
  · subst ν
    simp [orbitalIntegral, twistedOrbitalIntegral]
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  have ha' : Function.Injective a := fun i j hij => ha (by simp only [Pi.pow_apply,hij])
  obtain ⟨b,-,hO⟩ := integral_realSplitOrbit a ha' ν hn hi
  let t := fun i => Real.log |(a i : ℝ)|
  have ht (i) : Real.exp (t i) = |(a i : ℝ)| := Real.exp_log (abs_pos.mpr (a i).ne_zero)
  have hl : Continuous fun v : N => f (diagonalUnits a * v.val) :=
    f.continuous.comp (continuous_const.mul continuous_subtype_val)
  have hr : Continuous fun v : N => u ((D).lift ((2 : ℝ) • t,v)) :=
    h.2.2.1.comp ((D).continuous_lift.comp (continuous_const.prodMk continuous_id))
  have hv (v : N) : v.val⁻¹ * diagonalUnits a * v.val =
      diagonalUnits a * (realSplitDisplacement a v).val := by
    rw [realSplitDisplacement_val]
    group
  rw [hO f f.continuous h.orthogonal_conj, hO _ (h.2.2.1.comp (continuous_realSignedSquare _ _))
    (h.signed_orthogonal_conj _), ← map_pow, ← Complex.real_smul, ← Complex.real_smul,
    smul_comm _ b, smul_comm (Real.sqrt _) b]
  simp_rw [Function.comp_apply, realSignedSquare_split_orbit c a t ht, hv]
  rw [integral_realSplitDisplacement a ha' realUnipotentVolume hl,
    integral_realSplitDisplacement (a ^ 2) ha realUnipotentVolume hr, h.split_modulus a t ht]

end Langlands.KazhdanPatterson

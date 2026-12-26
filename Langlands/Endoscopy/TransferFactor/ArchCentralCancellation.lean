import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Cancellation of transfer multipliers on the twisted positive split centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral
open GroupScheme Global Global.AdelicGroupPoints Stabilization.TwistedElliptic

universe u v
variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (θ : G ≅ G)

/-- The character logarithm with its exact range on the twisted split centre. -/
def centreLog : positiveTwistedCentre θ ≃* Multiplicative (fixedSpace θ) :=
  let L : positiveTwistedCentre θ →* Multiplicative (fixedSpace θ) :=
    { toFun := fun z => Multiplicative.ofAdd ⟨characterLog F G z.val, log_mem_fixedSpace θ z⟩
      map_one' := congrArg Multiplicative.ofAdd (Subtype.ext (characterLog_one F G))
      map_mul' := fun z w => congrArg Multiplicative.ofAdd
        (Subtype.ext (characterLog_mul F G z.val w.val)) }
  MulEquiv.ofBijective L (by
    constructor
    · intro z w h
      let z' : positiveCentre G := ⟨z.val, z.property.1⟩
      let w' : positiveCentre G := ⟨w.val, w.property.1⟩
      have he : z' = w' := (finiteDimensional_and_bijective hG).2.1
        (congrArg (fun x : Multiplicative (fixedSpace θ) => x.toAdd.val) h)
      exact Subtype.ext (congrArg (fun t : positiveCentre G => t.val) he)
    · intro x
      have hx := x.toAdd.property
      change x.toAdd.val ∈ (fixedSpace θ : Set (RealCharacterDual F G)) at hx
      rw [← range_characterLog_positiveTwistedCentre hG θ] at hx
      obtain ⟨z, hz⟩ := hx
      exact ⟨z, congrArg Multiplicative.ofAdd (Subtype.ext hz)⟩)

variable {θ}

/-- The central one-parameter subgroup with logarithmic velocity `X`. -/
def flow (X : fixedSpace θ) (t : ℝ) : positiveTwistedCentre θ :=
  (centreLog hG θ).symm (Multiplicative.ofAdd (t • X))

@[simp] theorem flow_zero (X : fixedSpace θ) : flow hG X 0 = 1 := by
  simp [flow]

theorem flow_add (X : fixedSpace θ) (s t : ℝ) :
    flow hG X (s + t) = flow hG X s * flow hG X t := by
  simp [flow, add_smul]

include hG in
theorem exists_root (z : positiveTwistedCentre θ) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : positiveTwistedCentre θ, w ^ n = z := by
  refine ⟨flow hG ((centreLog hG θ) z).toAdd (n : ℝ)⁻¹, (centreLog hG θ).injective ?_⟩
  rw [map_pow, flow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]
  rfl

variable {I : Type v} [Fintype I] (a : I → positiveTwistedCentre θ →* ℂˣ)

/-- Product of the local characters on corresponding translates. -/
def multiplier : positiveTwistedCentre θ →* ℂˣ where
  toFun z := ∏ i, a i z
  map_one' := by simp
  map_mul' z w := by simp [Finset.prod_mul_distrib]

@[simp] theorem multiplier_val (z : positiveTwistedCentre θ) :
    (multiplier a z : ℂ) = ∏ i, (a i z : ℂ) := by
  change ((∏ i, a i z : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]

include hG in
theorem cancel_of_bounded_exponent {n : ℕ} (hn : n ≠ 0)
    (h : ∀ z, (∏ i, a i z) ^ n = 1) : multiplier a = 1 := by
  apply MonoidHom.ext
  intro z
  obtain ⟨w, rfl⟩ := exists_root hG z hn
  rw [map_pow]
  exact h w

private theorem exp_formula (f : ℝ → ℂ) (h₁ : f 0 = 1)
    (hm : ∀ s t, f (s + t) = f s * f t) {d : ℂ} (hd : HasDerivAt f d 0) (t : ℝ) :
    f t = Complex.exp (t * d) := by
  have hf (s : ℝ) : HasDerivAt f (f s * d) s := by
    have h : HasDerivAt f d (s - s) := by simpa using hd
    have he : (fun x => f s * f (x - s)) = f := by
      funext x
      rw [← hm, show s + (x - s) = x by abel]
    have h' := (h.comp_sub_const s s).const_mul (f s)
    rw [he] at h'
    exact h'
  let g : ℝ → ℂ := fun s => f s * Complex.exp (-(s * d))
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := s))
    convert (hf s).mul (h.mul_const d).neg.cexp using 1
    ring
  have ht := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  simpa [g, h₁, Complex.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Complex.exp_ne_zero _)] using ht

theorem multiplier_deriv (X : fixedSpace θ) (d : I → ℂ)
    (hd : ∀ i, HasDerivAt (fun t => (a i (flow hG X t) : ℂ)) (d i) 0) :
    HasDerivAt (fun t => (multiplier a (flow hG X t) : ℂ)) (∑ i, d i) 0 := by
  classical
  simpa using HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun i t => (a i (flow hG X t) : ℂ)) (f' := d) (fun i _ => hd i)

/-- Along each logarithmic direction, first derivatives at the identity
determine the full scalar, even away from the identity. -/
theorem multiplier_flow (X : fixedSpace θ) (d : I → ℂ)
    (hd : ∀ i, HasDerivAt (fun t => (a i (flow hG X t) : ℂ)) (d i) 0) (t : ℝ) :
    (multiplier a (flow hG X t) : ℂ) = Complex.exp (t * ∑ i, d i) := by
  refine exp_formula _ (by rw [flow_zero, map_one, Units.val_one]) ?_
    (multiplier_deriv hG a X d hd) t
  intro s r
  rw [flow_add, map_mul, Units.val_mul]

/-- Infinitesimal cancellation need only be checked on a spanning set. -/
theorem cancel_iff {S : Set (fixedSpace θ)} (hS : Submodule.span ℝ S = ⊤)
    (d : fixedSpace θ → I → ℂ)
    (hd : ∀ X ∈ S, ∀ i, HasDerivAt (fun t => (a i (flow hG X t) : ℂ)) (d X i) 0) :
    multiplier a = 1 ↔ ∀ X ∈ S, ∑ i, d X i = 0 := by
  constructor
  · intro h X hX
    have h' := multiplier_deriv hG a X (d X) (hd X hX)
    rw [h] at h'
    exact h'.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  · intro h
    have ht (X : fixedSpace θ) : ∀ t : ℝ, multiplier a (flow hG X t) = 1 := by
      have hX : X ∈ Submodule.span ℝ S := by rw [hS]; exact Submodule.mem_top
      induction hX using Submodule.span_induction with
      | mem X hX =>
        intro t
        apply Units.ext
        rw [multiplier_flow hG a X (d X) (hd X hX), h X hX, mul_zero, Complex.exp_zero,
          Units.val_one]
      | zero => simp [flow]
      | add X Y _ _ hx hy =>
        intro t
        have e : flow hG (X + Y) t = flow hG X t * flow hG Y t := by
          simp [flow, smul_add]
        rw [e, map_mul, hx, hy, mul_one]
      | smul r X _ hx =>
        intro t
        simpa only [flow, mul_smul] using hx (t * r)
    apply MonoidHom.ext
    intro z
    simpa [flow] using ht ((centreLog hG θ) z).toAdd 1

end Langlands.Endoscopy.TransferFactor.ArchCentral

import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittClosure
import Langlands.Shimura.PEL.HarrisKottwitzCMResidueEmbedding

/-! # The two Witt roots of an unramified imaginary quadratic generator -/
noncomputable section
open NumberField IsLocalRing
open scoped NumberField
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzDual KottwitzLocal KottwitzUnramified CrystalPeriod

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "B" => AlgebraicClosure F
local notation "ι" => algebraMap W F
local notation "ι'" => algebraMap F B
local notation "ρ" => (WittVector.constantCoeff : W →+* k)
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "O" => geometricIntegers p

private theorem quadratic_roots {R : Type} [CommRing R] [IsDomain R] (t d : ℤ)
    {a b : R} (hne : a ≠ b) (ha : a ^ 2 - t * a + d = 0) (hb : b ^ 2 - t * b + d = 0) :
    a + b = t ∧ a * b = d := by
  have h : (a - b) * (a + b - t) = 0 := by linear_combination ha - hb
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨h', by linear_combination a * h' - ha⟩

private theorem lift_simple {a b : k} (t d : ℤ) (hs : a + b = t) (hm : a * b = d)
    (hn : a ≠ b) : ∃ u : W, ρ u = a ∧ u ^ 2 - t * u + d = 0 := by

  let f : Polynomial W := Polynomial.X ^ 2 - (Polynomial.C (t : W) * Polynomial.X - Polynomial.C (d : W))
  have hf : f.Monic := by
    apply Polynomial.monic_X_pow_sub
    apply (Polynomial.degree_sub_le _ _).trans_lt
    apply max_lt
    · apply (Polynomial.degree_C_mul_X_le _).trans_lt
      norm_num
    · apply Polynomial.degree_C_le.trans_lt
      norm_num
  obtain ⟨x, hx⟩ := WittVector.constantCoeff_surjective p a
  have he : f.eval x ∈ Ideal.span {(p : W)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_intCast, map_sub, map_pow, map_mul, map_intCast,
      hx, ← hs, ← hm]
    ring
  have hd : IsUnit (f.derivative.eval x) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change ρ (f.derivative.eval x) ≠ 0
    have h : ρ (f.derivative.eval x) = a - b := by
      rw [show f.derivative.eval x = x * 2 - (t : W) by simp [f]; ring,
        map_sub, map_mul, map_ofNat, map_intCast, hx, ← hs]
      ring
    rw [h]; exact sub_ne_zero.mpr hn
  obtain ⟨u, hu, hux⟩ := HenselianRing.is_henselian _ hf x he (hd.map (Ideal.Quotient.mk _))
  rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero, hx] at hux
  refine ⟨u, hux, ?_⟩
  simpa [Polynomial.IsRoot, f, sub_sub_eq_add_sub, sub_add_eq_add_sub] using hu

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    (C : WittClosure p k) (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ)
local notation "τ'" => ComplexEmbedding.conjugate τ

/-- One integral element separating the two embeddings after reduction,
with roots labeled in the given Witt coefficient comparison. -/
structure WittQuadratic where
  x : 𝓞 L
  t : ℤ
  d : ℤ
  equation : x ^ 2 - t * x + d = 0
  a : W
  b : W
  sum : a + b = t
  prod : a * b = d
  unit : IsUnit (a - b)
  first : C.map (θ (τ x)) = ι' (ι a)
  second : C.map (θ (τ' x)) = ι' (ι b)

namespace WittQuadratic

private theorem lift_one (y z : O) (t d : ℤ) (hs : y + z = t) (hm : y * z = d)
    (hn : C.reduction y ≠ C.reduction z) :
    ∃ u : W, C.map y.val = ι' (ι u) ∧ ρ u = C.reduction y := by
  obtain ⟨u, hu, he⟩ := lift_simple (p := p) t d
    (by rw [← map_add, hs, map_intCast]) (by rw [← map_mul, hm, map_intCast]) hn
  refine ⟨u, ?_, hu⟩
  let g := C.map.comp (O).subtype
  have h : (ι' (ι u) - g y) * (ι' (ι u) - g z) = 0 := by
    have hs' : g y + g z = t := by rw [← map_add, hs, map_intCast]
    have hm' : g y * g z = d := by rw [← map_mul, hm, map_intCast]
    have he' := congrArg ((ι').comp (ι)) he
    simp only [RingHom.comp_apply, map_add, map_sub, map_pow, map_mul, map_intCast, map_zero] at he'
    linear_combination he' - ι' (ι u) * hs' + hm'
  rcases mul_eq_zero.mp h with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact (hn (hu.symm.trans (C.reduction_eq z u (sub_eq_zero.mp h).symm).symm)).elim

theorem nonempty (hu : IsUnramifiedAt (rationalPrimePlace p) L) :
    Nonempty (WittQuadratic C θ τ) := by
  have hd : cmResidueEmbedding θ τ ≠ cmResidueEmbedding θ (τ') := by
    intro h
    exact IsTotallyComplex.complexEmbedding_not_isReal τ
      (cmResidueEmbedding_injective θ hu h.symm)
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show ⇑(cmResidueEmbedding θ τ) ≠
    ⇑(cmResidueEmbedding θ (τ')) from fun h => hd (DFunLike.coe_injective h))
  let y := cmIntegralEmbedding θ τ x
  let z := cmIntegralEmbedding θ (τ') x
  have hn : C.reduction y ≠ C.reduction z := fun h => hx (C.residueEmbedding.injective h)
  have : Algebra.IsQuadraticExtension ℤ (𝓞 L) :=
    { finrank_eq_two' := by rw [RingOfIntegers.rank, Algebra.IsQuadraticExtension.finrank_eq_two ℚ L] }
  let t := Algebra.trace ℤ (𝓞 L) x
  let d := Algebra.norm ℤ x
  have he : x ^ 2 - t * x + d = 0 := by
    simpa [Algebra.smul_def, t, d] using
      Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero ℤ x
  have eval (f : 𝓞 L →+* O) : f x ^ 2 - t * f x + d = 0 := by
    simpa using congrArg f he
  obtain ⟨hs, hm⟩ := quadratic_roots t d (show y ≠ z from fun h => hn (congrArg _ h))
    (eval _) (eval _)
  obtain ⟨a, ha, har⟩ := lift_one C y z t d hs hm hn
  obtain ⟨b, hb, hbr⟩ := lift_one C z y t d ((add_comm ..).trans hs) ((mul_comm ..).trans hm) hn.symm
  refine ⟨⟨x, t, d, he, a, b, ?_, ?_, ?_, ha, hb⟩⟩
  · apply IsFractionRing.injective W F
    apply (ι').injective
    rw [map_add, map_add, ← ha, ← hb, ← map_add, map_intCast, map_intCast,
      ← show (y + z).val = y.val + z.val from rfl, hs]
    simp
  · apply IsFractionRing.injective W F
    apply (ι').injective
    rw [map_mul, map_mul, ← ha, ← hb, ← map_mul, map_intCast, map_intCast,
      ← show (y * z).val = y.val * z.val from rfl, hm]
    simp
  · apply WittVector.isUnit_of_coeff_zero_ne_zero
    change ρ (a - b) ≠ 0
    rw [map_sub, har, hbr]
    exact sub_ne_zero.mpr hn

variable {C θ τ} (Q : WittQuadratic C θ τ)

section
omit [PerfectRing k p] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
theorem reduction_first : C.reduction (cmIntegralEmbedding θ τ Q.x) = ρ Q.a :=
  C.reduction_eq _ Q.a Q.first

theorem reduction_second : C.reduction (cmIntegralEmbedding θ (τ') Q.x) = ρ Q.b :=
  C.reduction_eq _ Q.b Q.second

theorem reduction_ne : ρ Q.a ≠ ρ Q.b := sub_ne_zero.mp <| by
  rw [← map_sub]
  exact (Q.unit.map (ρ)).ne_zero
end

omit [PerfectRing k p] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in

private theorem reduction_frob (x : 𝓞 L) :
    C.reduction (cmIntegralEmbedding θ ((frobeniusPerm L p θ).symm τ) x) =
      C.reduction (cmIntegralEmbedding θ τ x) ^ p := by
  let y := cmIntegralEmbedding θ τ x
  let z := cmIntegralEmbedding θ ((frobeniusPerm L p θ).symm τ) x
  have hy : ‖y.val‖ ≤ 1 := by
    have h := y.property
    rw [Valuation.mem_integer_iff, PadicAlgCl.valuation_def] at h
    exact NNReal.coe_le_one.mpr h
  have hz : z.val = (geometricFrobenius p)⁻¹ y.val := by
    apply (geometricFrobenius p).injective
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    change geometricFrobenius p (θ ((frobeniusPerm L p θ).symm τ x)) = θ (τ x)
    rw [← theta_frobeniusPerm_apply, Equiv.apply_symm_apply]
  have hlt : ‖(z - y ^ p).val‖ < 1 := by
    change ‖z.val - y.val ^ p‖ < 1
    rw [hz]
    simpa only [pow_one] using norm_geometricFrobenius_inv_pow_sub_lt 1 y.val hy
  rw [← map_pow, ← sub_eq_zero, ← map_sub, ← WittClosure.residueEmbedding_apply,
    map_eq_zero_iff _ C.residueEmbedding.injective, residue_eq_zero_iff, mem_maximalIdeal]
  apply (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v := (PadicAlgCl.valued p).v)
    (x := z - y ^ p)).mpr
  rw [PadicAlgCl.valuation_def]
  exact NNReal.coe_lt_one.mp hlt


omit [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in
private theorem frob_cases :
    ((σ) Q.a = Q.a ∧ (σ) Q.b = Q.b) ∨ ((σ) Q.a = Q.b ∧ (σ) Q.b = Q.a) := by
  have hs := congrArg (σ) Q.sum
  have hm := congrArg (σ) Q.prod
  rw [map_add, map_intCast, ← Q.sum] at hs
  rw [map_mul, map_intCast, ← Q.prod] at hm
  have hz : ((σ) Q.a - Q.a) * ((σ) Q.a - Q.b) = 0 := by
    linear_combination (σ) Q.a * hs - hm
  rcases mul_eq_zero.mp hz with h | h
  · rw [sub_eq_zero] at h
    exact .inl ⟨h, add_left_cancel (h ▸ hs)⟩
  · rw [sub_eq_zero] at h
    rw [h, add_comm Q.a] at hs
    exact .inr ⟨h, add_left_cancel hs⟩

omit [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] in
theorem frobenius_fixed (h : frobeniusPerm L p θ τ = τ) :
    (σ) Q.a = Q.a ∧ (σ) Q.b = Q.b := by
  refine Q.frob_cases.resolve_right fun he => Q.reduction_ne ?_
  have H := reduction_frob (C := C) (θ := θ) (τ := τ) Q.x
  rw [(frobeniusPerm L p θ).symm_apply_eq.mpr h.symm, Q.reduction_first] at H
  exact H.trans ((WittVector.coeff_frobenius_charP p Q.a 0).symm.trans (congrArg (ρ) he.1))

theorem frobenius_swaps (h : frobeniusPerm L p θ τ ≠ τ) :
    (σ) Q.a = Q.b ∧ (σ) Q.b = Q.a := by
  refine Q.frob_cases.resolve_left fun he => Q.reduction_ne.symm ?_
  have H := reduction_frob (C := C) (θ := θ) (τ := τ) Q.x
  have hi : (frobeniusPerm L p θ).symm τ = τ' :=
    (eq_or_eq_conjugate_of_quadratic _ τ).resolve_left fun e => h ((frobeniusPerm L p θ).symm_apply_eq.mp e).symm
  rw [hi, Q.reduction_second, Q.reduction_first] at H
  exact H.trans ((WittVector.coeff_frobenius_charP p Q.a 0).symm.trans (congrArg (ρ) he.1))

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount

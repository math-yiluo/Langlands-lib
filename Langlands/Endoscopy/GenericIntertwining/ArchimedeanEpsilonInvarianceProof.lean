import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEpsilonInvariance
import Langlands.LocalFactor.BrauerKernel.Trace
import Langlands.Weil.RealAbelianizationStatement
import Langlands.Weil.Representation.Determinant
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Recovering archimedean epsilon multipliers from trace and determinant -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open FiniteRepresentation

namespace ArchimedeanPhase

private def power (k : ℤ) : Circle →* ℂ where
  toFun z := (z : ℂ) ^ k
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow]

private theorem power_injective : Function.Injective power := by
  intro k l h
  by_contra hn
  have hm : ((k - l : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hn
  let z := Circle.exp (Real.pi / ((k - l : ℤ) : ℝ))
  have he : z ^ k = z ^ l := Subtype.ext (DFunLike.congr_fun h z)
  have hp : z ^ (k - l) = 1 := by rw [zpow_sub, he, mul_inv_cancel]
  unfold z at hp
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hm] at hp
  exact Circle.exp_pi_ne_one hp

private def mode (k : ℤ) : Circle → ℂ := power k

/-- A linear functional with prescribed values on the circle characters. Its
values away from their span play no role. -/
private def moment : (Circle → ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun k : ℤ => (k.natAbs : ℂ))).comp
    (Finsupp.linearCombination ℂ mode).leftInverse

private theorem moment_mode (k : ℤ) : moment (mode k) = (k.natAbs : ℂ) := by
  have hi : LinearIndependent ℂ mode :=
    (linearIndependent_monoidHom Circle ℂ).comp power power_injective
  have h := LinearMap.leftInverse_apply_of_inj (linearIndependent_iff_ker.mp hi)
    (Finsupp.single k (1 : ℂ))
  rw [Finsupp.linearCombination_single, one_smul] at h
  rw [moment, LinearMap.comp_apply, h, Finsupp.linearCombination_single, one_smul]

variable {G : Type} [Group G]

private theorem trace_line (χ : G →* ℂˣ) (w : G) :
    traceFunction (FiniteRepresentation.of (characterRepresentation χ)) w = (χ w : ℂ) := by
  change LinearMap.trace ℂ ℂ ((χ w : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id, Module.finrank_self]
  simp

private theorem trace_add (A B : FiniteRepresentation ℂ G) (w : G) :
    traceFunction (sum A B) w = traceFunction A w + traceFunction B w := by
  exact LinearMap.trace_prodMap' (A.representation w) (B.representation w)

private theorem trace_empty [TopologicalSpace G] (w : G) :
    traceFunction (zeroRepresentation G).val w = 0 := by
  change LinearMap.trace ℂ (Fin 0 → ℂ) LinearMap.id = 0
  rw [LinearMap.trace_id, Module.finrank_fin_fun, Nat.cast_zero]

private theorem trace_restrict_add (A B : FiniteRepresentation ℂ G) (f : Circle → G) :
    traceFunction (sum A B) ∘ f = traceFunction A ∘ f + traceFunction B ∘ f :=
  funext fun z => trace_add A B (f z)

private theorem trace_restrict_empty [TopologicalSpace G] (f : Circle → G) :
    traceFunction (zeroRepresentation G).val ∘ f = 0 := funext fun z => trace_empty (f z)

private theorem character_circle (d : ComplexCharacterData) (z : Circle) :
    (d.character (Circle.toUnits z) : ℂ) = mode d.weight z := by
  rw [d.character_eq]
  change ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ d.weight *
    (‖(z : ℂ)‖ : ℂ) ^ (2 * d.exponent) = (z : ℂ) ^ d.weight
  simp

private theorem trace_complex (d : ComplexCharacterData) :
    traceFunction d.representation.val ∘ Circle.toUnits = mode d.weight := by
  funext z
  exact (trace_line d.character.toMonoidHom _).trans (character_circle d z)

private def rotation (z : Circle) : RealWeil := RealWeil.ofComplex (Circle.toUnits z)

private theorem trace_real_line (d : RealCharacterData) :
    traceFunction d.representation.val ∘ rotation = mode 0 := by
  funext z
  have hz : complexNorm (Circle.toUnits z) = 1 := by
    apply Units.ext
    change Complex.normSq (z : ℂ) = 1
    simp [Complex.normSq_eq_norm_sq]
  refine (trace_line (d.character.comp RealWeil.abelianCoordinate).toMonoidHom (rotation z)).trans ?_
  change (d.character (RealWeil.abelianCoordinate (rotation z)) : ℂ) = (z : ℂ) ^ (0 : ℤ)
  rw [rotation, RealWeil.abelianCoordinate_ofComplex, hz, map_one, Units.val_one, zpow_zero]

private theorem trace_real_j (d : RealCharacterData) :
    traceFunction d.representation.val RealWeil.j = 1 - 2 * (d.parity.val : ℂ) := by
  refine (trace_line (d.character.comp RealWeil.abelianCoordinate).toMonoidHom RealWeil.j).trans ?_
  change (d.character (RealWeil.abelianCoordinate RealWeil.j) : ℂ) = _
  rw [RealWeil.abelianCoordinate_j, d.character_eq]
  have h := d.parity.isLt
  rcases show d.parity.val = 0 ∨ d.parity.val = 1 by omega with h0|h1
  · simp [h0]
  · norm_num [h1]

private theorem trace_induced (d : ComplexCharacterData) :
    traceFunction d.realInducedRepresentation.val ∘ rotation = mode d.weight + mode (-d.weight) := by
  funext z
  have hz : star (Circle.toUnits z) = Circle.toUnits z⁻¹ := by
    apply Units.ext
    change star (z : ℂ) = ((z⁻¹ : Circle) : ℂ)
    exact (Circle.coe_inv_eq_conj z).symm
  change LinearMap.trace ℂ (ℂ × ℂ) (twoDimensionalAction d.character
    (RealWeil.ofComplex (Circle.toUnits z))) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.finTwoProd ℂ), Matrix.trace_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr,
    twoDimensionalAction_ofComplex, hz, character_circle]
  simp [mode, power, zpow_neg]

private theorem trace_induced_j (d : ComplexCharacterData) :
    traceFunction d.realInducedRepresentation.val RealWeil.j = 0 := by
  change LinearMap.trace ℂ (ℂ × ℂ) (twoDimensionalAction d.character RealWeil.j) = _
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.finTwoProd ℂ), Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

private theorem complex_phase (ds : List ComplexCharacterData) :
    ∃ n : ℕ, moment (traceFunction (complexModel ds).val ∘ Circle.toUnits) = (n : ℂ) ∧
      (ds.map fun d => Complex.I ^ d.weight.natAbs).prod = Complex.I ^ n := by
  induction ds with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    rw [complexModel, trace_restrict_empty, map_zero, Nat.cast_zero]
  | cons d ds ih =>
    obtain ⟨n, hn, hs⟩ := ih
    refine ⟨d.weight.natAbs + n, ?_, ?_⟩
    · rw [complexModel_cons, continuousSum_val, trace_restrict_add, map_add, hn,
        trace_complex, moment_mode, Nat.cast_add]
    · rw [List.map_cons, List.prod_cons, hs, pow_add]

private theorem real_block (x : RealBlock) :
    ∃ n : ℕ, moment (traceFunction x.representation.val ∘ rotation) + (x.rank : ℂ) -
      traceFunction x.representation.val RealWeil.j = 2 * (n : ℂ) ∧
      (x.standardEpsilon : ℂ) = Complex.I ^ n := by
  cases x with
  | character d =>
    refine ⟨d.parity.val, ?_, rfl⟩
    rw [RealBlock.representation, RealBlock.rank, trace_real_line, moment_mode, trace_real_j]
    simp only [Int.natAbs_zero, Nat.cast_zero, Nat.cast_one]
    ring
  | induced d =>
    refine ⟨d.weight.natAbs + 1, ?_, rfl⟩
    rw [RealBlock.representation, RealBlock.rank, trace_induced, map_add,
      moment_mode, moment_mode, Int.natAbs_neg, trace_induced_j]
    push_cast
    ring

private theorem real_phase (xs : List RealBlock) :
    ∃ n : ℕ, moment (traceFunction (realModel xs).val ∘ rotation) + (realRank xs : ℂ) -
      traceFunction (realModel xs).val RealWeil.j = 2 * (n : ℂ) ∧
      (xs.map fun x => (x.standardEpsilon : ℂ)).prod = Complex.I ^ n := by
  induction xs with
  | nil =>
    refine ⟨0, ?_, by simp⟩
    rw [realModel, trace_restrict_empty, map_zero, trace_empty]
    simp
  | cons x xs ih =>
    obtain ⟨n, hn, hs⟩ := ih
    obtain ⟨m, hm, ht⟩ := real_block x
    refine ⟨m + n, ?_, ?_⟩
    · rw [realModel_cons, continuousSum_val, trace_restrict_add, map_add, trace_add,
        realRank_cons, Nat.cast_add, Nat.cast_add, mul_add, ← hn, ← hm]
      ring
    · rw [List.map_cons, List.prod_cons, hs, ht, pow_add]

private theorem det_line (χ : G →* ℂˣ) (w : G) :
    (FiniteRepresentation.of (characterRepresentation χ)).determinantCharacter w = χ w := by
  apply Units.ext
  change LinearMap.det ((χ w : ℂ) • LinearMap.id (R := ℂ) (M := ℂ)) = _
  rw [LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]

private theorem det_add (A B : FiniteRepresentation ℂ G) (w : G) :
    (sum A B).determinantCharacter w = A.determinantCharacter w * B.determinantCharacter w := by
  apply Units.ext
  exact LinearMap.det_prodMap (A.representation w) (B.representation w)

private theorem det_empty [TopologicalSpace G] (w : G) :
    (zeroRepresentation G).val.determinantCharacter w = 1 := by
  apply Units.ext
  exact LinearMap.det_id (A := ℂ) (M := Fin 0 → ℂ)

private theorem det_induced_complex (d : ComplexCharacterData) (z : ComplexWeil) :
    d.realInducedRepresentation.val.determinantCharacter (RealWeil.ofComplex z) =
      d.character (realToComplex (complexNorm z)) := by
  have h : realToComplex (complexNorm z) = z * star z := by
    apply Units.ext
    exact (Complex.mul_conj (z : ℂ)).symm
  rw [h, map_mul]
  apply Units.ext
  change LinearMap.det (twoDimensionalAction d.character (RealWeil.ofComplex z)) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr,
    twoDimensionalAction_ofComplex]

private theorem det_induced_j (d : ComplexCharacterData) :
    d.realInducedRepresentation.val.determinantCharacter RealWeil.j =
      -d.character (-1) := by
  apply Units.ext
  change LinearMap.det (twoDimensionalAction d.character RealWeil.j) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr]

/-- The real scaling multiplier is the determinant pulled back along real
abelianization, on both components of the Weil group. -/
theorem det_block (x : RealBlock) (w : RealWeil) :
    x.representation.val.determinantCharacter w =
      x.determinant (RealWeil.abelianCoordinate w) := by
  cases x with
  | character d => exact det_line (d.character.comp RealWeil.abelianCoordinate).toMonoidHom w
  | induced d =>
    rcases w with ⟨z, b⟩
    have hz := complexNorm_pos z
    cases b with
    | false =>
      change d.realInducedRepresentation.val.determinantCharacter (RealWeil.ofComplex z) =
        d.realInducedDeterminant (RealWeil.abelianCoordinate (RealWeil.ofComplex z))
      rw [det_induced_complex, RealWeil.abelianCoordinate_ofComplex]
      apply Units.ext
      rw [ComplexCharacterData.coe_realInducedDeterminant, abs_of_pos hz,
        div_self hz.ne', Complex.ofReal_one, one_mul]
    | true =>
      have he : ((z, true) : RealWeil) = RealWeil.ofComplex z * RealWeil.j := by
        change ((z, true) : RealWeil) = (z * 1 * 1, true)
        simp
      change d.realInducedRepresentation.val.determinantCharacter ((z, true) : RealWeil) =
        d.realInducedDeterminant (RealWeil.abelianCoordinate ((z, true) : RealWeil))
      have hm : realToComplex (complexNorm z * (-1)) = realToComplex (complexNorm z) * (-1) := by
        apply Units.ext
        change (((complexNorm z * (-1) : ℝˣ) : ℝ) : ℂ) = ((complexNorm z : ℝ) : ℂ) * ((-1 : ℂˣ) : ℂ)
        simp
      rw [he, map_mul, det_induced_complex, det_induced_j, map_mul,
        RealWeil.abelianCoordinate_ofComplex, RealWeil.abelianCoordinate_j]
      apply Units.ext
      rw [ComplexCharacterData.coe_realInducedDeterminant, hm, map_mul]
      change 0 < Complex.normSq (z : ℂ) at hz
      simp [neg_div]
      rw [abs_of_pos hz]
      exact div_self (Complex.ofReal_ne_zero.mpr hz.ne')

theorem complex_det (ds : List ComplexCharacterData) (a : ℂˣ) :
    (ds.map fun d => (d.character a : ℂ)).prod =
      ((complexModel ds).val.determinantCharacter a : ℂ) := by
  induction ds with
  | nil => rw [complexModel, det_empty]; rfl
  | cons d ds ih =>
    rw [complexModel_cons, continuousSum_val, det_add, Units.val_mul, List.map_cons,
      List.prod_cons, ih]
    exact congrArg (fun t : ℂˣ => (t : ℂ) * _) (det_line d.character.toMonoidHom a).symm

theorem real_det (xs : List RealBlock) (w : RealWeil) :
    (xs.map fun x => (x.determinant (RealWeil.abelianCoordinate w) : ℂ)).prod =
      ((realModel xs).val.determinantCharacter w : ℂ) := by
  induction xs with
  | nil => rw [realModel, det_empty]; rfl
  | cons x xs ih =>
    rw [realModel_cons, continuousSum_val, det_add, Units.val_mul, det_block,
      List.map_cons, List.prod_cons, ih]

end ArchimedeanPhase

open ArchimedeanPhase

universe u

theorem archimedeanEpsilonInvariance : ArchimedeanEpsilonInvarianceStatement.{u} := by
  constructor
  · intro V P Q a c hc s
    have e := P.intertwiner.trans Q.intertwiner.symm
    have hr := P.rank_eq.symm.trans Q.rank_eq
    obtain ⟨m, hm, hm'⟩ := complex_phase P.blocks
    obtain ⟨n, hn, hn'⟩ := complex_phase Q.blocks
    rw [traceFunction_eq_of_equiv e, hn] at hm
    have he : n = m := by exact_mod_cast hm
    apply Units.ext
    rw [ComplexPresentation.epsilon, ComplexPresentation.epsilon,
      coe_complexEpsilon, coe_complexEpsilon, complex_det, complex_det,
      determinantCharacter_eq e, hr, hm', hn', he]
  · intro V P Q a c hc s
    obtain ⟨w, rfl⟩ := RealWeil.abelianCoordinate_surjective a
    have e := P.intertwiner.trans Q.intertwiner.symm
    have hr := P.rank_eq.symm.trans Q.rank_eq
    obtain ⟨m, hm, hm'⟩ := real_phase P.blocks
    obtain ⟨n, hn, hn'⟩ := real_phase Q.blocks
    rw [traceFunction_eq_of_equiv e, hr, hn] at hm
    have he : n = m := by exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hm
    apply Units.ext
    rw [RealPresentation.epsilon, RealPresentation.epsilon, coe_realEpsilon, coe_realEpsilon,
      real_det, real_det, determinantCharacter_eq e, hr, hm', hn', he]

end Langlands.Endoscopy.GenericIntertwining

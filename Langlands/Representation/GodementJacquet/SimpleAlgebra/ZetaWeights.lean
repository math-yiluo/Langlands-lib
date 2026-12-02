import Langlands.Algebra.ReducedNormRegular
import Langlands.Automorphic.DivisionMemberGammaFactor
import Langlands.LocalField.Uniformizer
import Langlands.Representation.RankinSelberg.DeterminantSlices

/-! # Reduced norm weights of a simple algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Automorphic.DivisionHeckeClass Langlands.CentralSimple
open Langlands.LocalFactor.PadicAbelian Langlands.RankinSelberg
open scoped TensorProduct

universe u

section RegularNorm

variable {K B : Type u} [Field K] [Ring B] [Algebra K B] [FiniteDimensional K B]

/-- The order on the unit group is obtained from the regular determinant, which is continuous
in the module topology. -/
theorem continuous_regularNorm [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace B]
    [IsModuleTopology K B] : Continuous (Algebra.norm K : B → K) := by
  let b := Module.finBasis K B
  simp_rw [show (Algebra.norm K : B → K) = fun x => (Algebra.leftMulMatrix b x).det from
    funext (Algebra.norm_eq_matrix_det b)]
  exact (IsModuleTopology.continuous_of_linearMap
    (Algebra.leftMulMatrix b).toLinearMap).matrix_det

/-- On the original algebra, the regular determinant is the reduced norm to the degree. -/
theorem regularNorm_eq_reducedNorm_pow [Algebra.IsCentral K B] [IsSimpleRing B]
    (x : B) :
    Algebra.norm K x = reducedNorm K B K (1 ⊗ₜ[K] x) ^ reducedDegree K B := by
  calc
    Algebra.norm K x = Algebra.norm K (1 ⊗ₜ[K] x) := by
      simpa only [Algebra.TensorProduct.lid_tmul, one_smul] using
        Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid K B) (1 ⊗ₜ[K] x)
    _ = _ := norm_eq_reducedNorm_pow K B K _

end RegularNorm

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] {n : ℕ}

/-- The scalar unit in the algebra obtained from the chosen field uniformizer. -/
def uniformizerScalar (B : Type u) [Ring B] [Algebra F.Carrier B] : Bˣ :=
  Units.map (algebraMap F.Carrier B).toMonoidHom (uniformizerUnit T)

/-- The regular determinant order divided by the degree of the algebra. -/
def simpleNormOrder (n : ℕ) (g : Bˣ) : ℤ :=
  T.ord (Algebra.norm F.Carrier (g : B)) / (n : ℤ)

/-- The power of the normalized reduced norm on the unit group. -/
def simpleWeight (n : ℕ) (g : Bˣ) (s : ℂ) : ℂ :=
  spectralPoint T.residueCardinality s ^ simpleNormOrder T n g

variable [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
private theorem degree_eq (hn : Module.finrank F.Carrier B = n ^ 2) :
    reducedDegree F.Carrier B = n := by
  rw [reducedDegree, hn, pow_two, Nat.sqrt_eq]

omit [Algebra.IsCentral F.Carrier B] in
theorem degree_pos (hn : Module.finrank F.Carrier B = n ^ 2) : 0 < n :=
  degree_eq hn ▸ reducedDegree_pos F.Carrier B

/-- The regular order is an exact multiple of the degree. -/
theorem ord_regularNorm (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) :
    T.ord (Algebra.norm F.Carrier (g : B)) = (n : ℤ) * simpleNormOrder T n g := by
  have hD : (n : ℤ) ≠ 0 := by exact_mod_cast (degree_pos hn).ne'
  have he : T.ord (Algebra.norm F.Carrier (g : B)) =
      (n : ℤ) * T.ord (reducedNorm F.Carrier B F.Carrier (1 ⊗ₜ[F.Carrier] (g : B))) := by
    rw [regularNorm_eq_reducedNorm_pow, degree_eq hn, ← zpow_natCast,
      T.ord_zpow]
  simp only [simpleNormOrder, he, Int.mul_ediv_cancel_left _ hD]

/-- Reduced norm order is additive on multiplication of units. -/
theorem simpleNormOrder_mul (hn : Module.finrank F.Carrier B = n ^ 2) (g h : Bˣ) :
    simpleNormOrder T n (g * h) = simpleNormOrder T n g + simpleNormOrder T n h := by
  have hne (a : Bˣ) : Algebra.norm F.Carrier (a : B) ≠ 0 :=
    (Units.map (Algebra.norm F.Carrier) a).ne_zero
  have he := ord_regularNorm T hn (g * h)
  rw [Units.val_mul, map_mul, T.ord_mul (hne g) (hne h), ord_regularNorm T hn g,
    ord_regularNorm T hn h, ← mul_add] at he
  exact mul_left_cancel₀ (by exact_mod_cast (degree_pos hn).ne') he.symm

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
@[simp] theorem simpleNormOrder_one : simpleNormOrder T n (1 : Bˣ) = 0 := by
  simp [simpleNormOrder, T.ord_one]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
@[simp] theorem simpleWeight_one (s : ℂ) : simpleWeight T n (1 : Bˣ) s = 1 := by
  simp [simpleWeight]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
theorem simpleWeight_ne_zero (g : Bˣ) (s : ℂ) : simpleWeight T n g s ≠ 0 :=
  zpow_ne_zero _ (spectralPoint_ne_zero_of_pos
    (Nat.zero_lt_one.trans T.residueCardinality_gt_one) _)

/-- The norm weight is multiplicative in the unit variable. -/
theorem simpleWeight_mul (hn : Module.finrank F.Carrier B = n ^ 2)
    (g h : Bˣ) (s : ℂ) :
    simpleWeight T n (g * h) s = simpleWeight T n g s * simpleWeight T n h s := by
  simp only [simpleWeight, simpleNormOrder_mul T hn,
    zpow_add₀ (spectralPoint_ne_zero_of_pos (Nat.zero_lt_one.trans
      T.residueCardinality_gt_one) s)]

omit [FiniteDimensional F.Carrier B] [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
/-- The norm weight turns addition of exponents into multiplication. -/
theorem simpleWeight_add (g : Bˣ) (s t : ℂ) :
    simpleWeight T n g (s + t) = simpleWeight T n g s * simpleWeight T n g t := by
  have hq : (T.residueCardinality : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_one.trans T.residueCardinality_gt_one).ne'
  simp only [simpleWeight, spectralPoint, neg_add, Complex.cpow_add _ _ hq, mul_zpow]

omit [Algebra.IsCentral F.Carrier B] in
/-- The scalar uniformizer has reduced norm order equal to the degree. -/
theorem simpleNormOrder_uniformizerScalar (hn : Module.finrank F.Carrier B = n ^ 2) :
    simpleNormOrder T n (uniformizerScalar T B) = n := by
  have hD : (n : ℤ) ≠ 0 := by exact_mod_cast (degree_pos hn).ne'
  change T.ord (Algebra.norm F.Carrier (algebraMap F.Carrier B
    (uniformizerUnit T : F.Carrier))) / (n : ℤ) = _
  rw [Algebra.norm_algebraMap, hn, ← zpow_natCast, T.ord_zpow,
    uniformizerUnit_ord, mul_one, Nat.cast_pow, pow_two, Int.mul_ediv_cancel_left _ hD]

/-- The integrand convention using the determinant of left multiplication coincides with the
integer spectral power on units. -/
theorem reducedNormPower_eq_simpleWeight (hn : Module.finrank F.Carrier B = n ^ 2)
    (g : Bˣ) (s : ℂ) :
    reducedNormPower T.normalizedAbs n (g : B) s = simpleWeight T n g s := by
  have hD : (n : ℂ) ≠ 0 := by exact_mod_cast (degree_pos hn).ne'
  have harg : Complex.arg (T.residueCardinality : ℂ) = 0 := by
    simpa only [Complex.ofReal_natCast] using
      Complex.arg_ofReal_of_nonneg (show 0 ≤ (T.residueCardinality : ℝ) by positivity)
  have hne : Algebra.norm F.Carrier (g : B) ≠ 0 :=
    (Units.map (Algebra.norm F.Carrier) g).ne_zero
  change ((T.normalizedAbs (Algebra.norm F.Carrier (g : B)) : ℝ) : ℂ) ^ (s / n) = _
  rw [T.normalizedAbs_of_ne_zero hne,
    Complex.ofReal_zpow, Complex.ofReal_natCast, ← Complex.cpow_int_mul'
      (by simp [harg, Real.pi_pos]) (by simp [harg, Real.pi_pos.le])]
  rw [simpleWeight, spectralPoint, ← Complex.cpow_int_mul, ord_regularNorm T hn g]
  congr 1
  push_cast
  field_simp

/-- At the degree exponent the norm weight equals the additive modulus of multiplication. -/
theorem simpleWeight_degree (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) :
    simpleWeight T n g n = (T.normalizedAbs (Algebra.norm F.Carrier (g : B)) : ℂ) := by
  rw [← reducedNormPower_eq_simpleWeight T hn]
  change _ ^ ((n : ℂ) / n) = _
  rw [div_self (by exact_mod_cast (degree_pos hn).ne' : (n : ℂ) ≠ 0), Complex.cpow_one]
  rfl

omit [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
/-- The order function on units is continuous into the discrete integers. -/
theorem continuous_simpleNormOrder :
    letI := T.topology
    ∀ [TopologicalSpace B] [IsModuleTopology F.Carrier B],
      Continuous (simpleNormOrder T n : Bˣ → ℤ) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ _
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have h : Continuous (Units.map (Algebra.norm F.Carrier) : Bˣ → F.Carrierˣ) :=
    (continuous_regularNorm (K := F.Carrier) (B := B)).units_map _
  exact (continuous_of_discreteTopology : Continuous (fun m : ℤ => m / (n : ℤ))).comp
    ((continuous_ord_units T).comp h)

omit [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] in
theorem continuous_simpleWeight :
    letI := T.topology
    ∀ [TopologicalSpace B] [IsModuleTopology F.Carrier B] (s : ℂ),
      Continuous (fun g : Bˣ => simpleWeight T n g s) := by
  let := T.topology
  intro _ _ s
  exact (continuous_of_discreteTopology : Continuous
    (fun m : ℤ => spectralPoint T.residueCardinality s ^ m)).comp
    (continuous_simpleNormOrder T)

end Langlands.GodementJacquet.SimpleAlgebra

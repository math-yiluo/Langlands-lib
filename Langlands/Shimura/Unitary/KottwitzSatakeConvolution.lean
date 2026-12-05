import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzSatakeCoefficients

/-! # Convolution and the normalized Satake transform of a unitary chart -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open NumberField
open scoped Classical

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual LevelHecke

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S
local notation "μ" => AlgebraInvolution.Points.multiplier σ.rationalInvolution S

private theorem chartPrime_ne_zero (p : ℕ) [Fact p.Prime] : (p : PadicAlgCl p) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem IsCocharacterPoint.one :
    IsCocharacterPoint hΦ C e 0 (1 : G) := by
  refine ⟨by simp, fun x => ?_⟩
  simp [cocharExtend]

private theorem IsCocharacterPoint.mul {a b : Cocharacter E n} {t s : G}
    (ht : IsCocharacterPoint hΦ C e a t) (hs : IsCocharacterPoint hΦ C e b s) :
    IsCocharacterPoint hΦ C e (a + b) (t * s) := by
  have hp := chartPrime_ne_zero p
  refine ⟨?_, fun x => ?_⟩
  · rw [map_mul, Units.val_mul, map_mul, ht.1, hs.1, Prod.fst_add, zpow_add₀ hp]
  · rw [pointMatrices_mul, ht.2 x, hs.2 x, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    convert (zpow_add₀ hp (cocharExtend a x k) (cocharExtend b x k)).symm using 2
    simp only [cocharExtend, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring

private theorem IsUpperUnipotent.one : IsUpperUnipotent C e (1 : G) := by
  refine ⟨map_one μ, by simp, fun i k l h => ?_⟩
  simp [Matrix.one_apply_ne h.ne']

private theorem IsUpperUnipotent.mul {s t : G} (hs : IsUpperUnipotent C e s)
    (ht : IsUpperUnipotent C e t) : IsUpperUnipotent C e (s * t) := by
  refine ⟨by rw [map_mul, hs.1, ht.1, one_mul], fun i k => ?_, fun i k l h => ?_⟩
  · rw [pointMatrices_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hs.2.1, ht.2.1, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [hs.2.2 i k l h, zero_mul]
      · rw [ht.2.2 i l k h, mul_zero]
    · simp
  · have hs' : Matrix.IsUpperTriangular (pointMatrices C e s i) := fun {k l} => hs.2.2 i k l
    have ht' : Matrix.IsUpperTriangular (pointMatrices C e t i) := fun {k l} => ht.2.2 i k l
    rw [pointMatrices_mul]
    exact hs'.mul ht' h

private theorem IsCocharacterPoint.conj_unipotent {b : Cocharacter E n} {s t : G}
    (hs : IsCocharacterPoint hΦ C e b s) (ht : IsUpperUnipotent C e t) :
    IsUpperUnipotent C e (s⁻¹ * t * s) := by
  have hp := chartPrime_ne_zero p
  have hm (x : (E →+* ℝ) × Bool) :
      pointMatrices C e s⁻¹ (cmFactorEmbeddingEquiv Φ hΦ x) =
        Matrix.diagonal (fun k => (p : PadicAlgCl p) ^ (-cocharExtend b x k)) := by
    let i := cmFactorEmbeddingEquiv Φ hΦ x
    let M := Matrix.diagonal (fun k => (p : PadicAlgCl p) ^ (-cocharExtend b x k))
    have hM : pointMatrices C e s i * M = 1 := by
      change pointMatrices C e s (cmFactorEmbeddingEquiv Φ hΦ x) * M = 1
      rw [hs.2 x]
      dsimp only [M]
      rw [Matrix.diagonal_mul_diagonal]
      simp only [← zpow_add₀ hp, add_neg_cancel, zpow_zero, Matrix.diagonal_one]
    calc
      pointMatrices C e s⁻¹ i = pointMatrices C e s⁻¹ i * (pointMatrices C e s i * M) := by
        rw [hM, mul_one]
      _ = M := by rw [← mul_assoc, pointMatrices_inv_mul, one_mul]
  have he (x : (E →+* ℝ) × Bool) (k l : Fin n) :
      pointMatrices C e (s⁻¹ * t * s) (cmFactorEmbeddingEquiv Φ hΦ x) k l =
        (p : PadicAlgCl p) ^ (-cocharExtend b x k) *
          pointMatrices C e t (cmFactorEmbeddingEquiv Φ hΦ x) k l *
          (p : PadicAlgCl p) ^ cocharExtend b x l := by
    rw [pointMatrices_mul, pointMatrices_mul, hs.2 x, hm x,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine ⟨by rw [map_mul, map_mul, map_inv, ht.1, mul_one, inv_mul_cancel], ?_, ?_⟩
  · intro i k
    obtain ⟨x, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
    rw [he, ht.2.1, mul_one, ← zpow_add₀ hp, neg_add_cancel, zpow_zero]
  · intro i k l h
    obtain ⟨x, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
    rw [he, ht.2.2 _ _ _ h, mul_zero, zero_mul]

variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

/-- The neutral coset has exponent zero. -/
theorem IwasawaExponents.exponent_one : I.exponent ((1 : G) : G ⧸ J) = 0 := by
  refine (I.exponent_spec ((1 : G) : G ⧸ J) (0 : Cocharacter E n)).mpr
    ⟨(1 : G), (1 : G), IsCocharacterPoint.one, IsUpperUnipotent.one, ?_⟩
  change ((1 : G) : G ⧸ J) = ((1 * 1 : G) : G ⧸ J)
  rw [one_mul]

/-- A representative of the form `t u` translates exponents by the exponent of `t`. -/
theorem IwasawaExponents.exponent_smul {a : Cocharacter E n} {t u : G}
    (ht : IsCocharacterPoint hΦ C e a t) (hu : IsUpperUnipotent C e u) (q : G ⧸ J) :
    I.exponent ((t * u) • q) = a + I.exponent q := by
  obtain ⟨s, v, hs, hv, hq⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  refine (I.exponent_spec _ _).mpr ⟨t * s, s⁻¹ * u * s * v, ht.mul hs,
    (hs.conj_unipotent hu).mul hv, ?_⟩
  rw [hq, MulAction.Quotient.smul_mk, smul_eq_mul]
  congr 1
  group

private def satakeWeight (r : ℕ) (a : Cocharacter E n) : ℂ :=
  (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing a)

private theorem satakeWeight_add (r : ℕ) (a b : Cocharacter E n) :
    satakeWeight (p := p) r (a + b) = satakeWeight (p := p) r a * satakeWeight (p := p) r b := by
  have hs : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by
      exact_mod_cast (Fact.out : p.Prime).pos))
  have h : twoRhoPairing (a + b) = twoRhoPairing a + twoRhoPairing b := by
    simp only [twoRhoPairing, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [satakeWeight, h, mul_add, zpow_add₀ hs]
  rfl

/-- A Satake coefficient is the sum over its exponent fibre multiplied by the half modulus. -/
theorem satakeTransform_apply (r : ℕ) (f : LevelHeckeAlgebra ℚ J) (a : Cocharacter E n) :
    satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r (J := J) I f a =
    ((f.val.mapDomain I.exponent a : ℚ) : ℂ) *
      (Real.sqrt (p : ℝ) : ℂ) ^ (-(r : ℤ) * twoRhoPairing a) :=
  grouped_coefficients_apply f.val I.exponent (satakeWeight (p := p) r) a

private def satakeSum (r : ℕ) : (G ⧸ J →₀ ℚ) →+ AddMonoidAlgebra ℂ (Cocharacter E n) :=
  Finsupp.liftAddHom fun q =>
    { toFun := fun x => AddMonoidAlgebra.single (I.exponent q) ((x : ℂ) * satakeWeight (p := p) r (I.exponent q))
      map_zero' := by simp
      map_add' x y := by rw [Rat.cast_add, add_mul, AddMonoidAlgebra.single_add] }

private theorem satakeSum_apply (r : ℕ) (f : G ⧸ J →₀ ℚ) :
    satakeSum I r f = f.sum fun q x =>
      AddMonoidAlgebra.single (I.exponent q) ((x : ℂ) * satakeWeight (p := p) r (I.exponent q)) :=
  Finsupp.liftAddHom_apply _ _

private theorem satakeSum_eq (r : ℕ) (f : LevelHeckeAlgebra ℚ J) :
    satakeSum I r f.val = AddMonoidAlgebra.ofCoeff
      (satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r (J := J) I f) := by
  rw [satakeSum_apply, satakeTransform, AddMonoidAlgebra.ofCoeff_finsuppSum]
  rfl

private theorem satakeSum_mul (r : ℕ) (f g : HeckeSpace ℚ J J) :
    satakeSum I r (heckeMul ℚ J J J f g).val = satakeSum I r f.val * satakeSum I r g.val := by
  have h (q : G ⧸ J) : ∃ t u : G, IsCocharacterPoint hΦ C e (I.exponent q) t ∧
      IsUpperUnipotent C e u ∧ q = ((t * u : G) : G ⧸ J) :=
    (I.exponent_spec q (I.exponent q)).mp rfl
  choose t u ht hu hq using h
  have hconv : (heckeMul ℚ J J J f g).val =
      f.val.sum fun q x => x • g.val.mapDomain ((t q * u q) • ·) := by
    rw [heckeAct_coe, frobenius_apply, Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun q _ => ?_
    have hvector : cosetVector (permRep ℚ J) g q = g.val.mapDomain ((t q * u q) • ·) :=
      congrArg (cosetVector (permRep ℚ J) g) (hq q)
    rw [hvector]
  rw [hconv, map_finsuppSum, satakeSum_apply I r f.val, satakeSum_apply I r g.val]
  simp only [Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [satakeSum_apply, Finsupp.sum_smul_index', Finsupp.sum_mapDomain_index]
  · simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [I.exponent_smul (ht q) (hu q), AddMonoidAlgebra.single_mul_single,
      satakeWeight_add (p := p) r, smul_eq_mul, Rat.cast_mul]
    congr 1
    ring
  · intro q'
    simp
  · intro q' x y
    simp only [smul_eq_mul, Rat.cast_mul, Rat.cast_add, mul_add, add_mul,
      AddMonoidAlgebra.single_add]
  · intro q'
    simp

/-- The normalized Satake transform as a ring homomorphism, using the supplied Iwasawa exponents. -/
def satakeRingHom (r : ℕ) : LevelHeckeAlgebra ℚ J →+* AddMonoidAlgebra ℂ (Cocharacter E n) where
  toFun f := satakeSum I r f.val
  map_zero' := map_zero (satakeSum I r)
  map_add' f g := map_add (satakeSum I r) f.val g.val
  map_one' := by
    rw [LevelHeckeAlgebra.one_def, unitElement_coe, satakeSum_apply, Finsupp.sum_single_index
      (by simp), I.exponent_one]
    simp [satakeWeight, twoRhoPairing, AddMonoidAlgebra.one_def]
  map_mul' f g := satakeSum_mul I r f g

@[simp] theorem satakeRingHom_apply (r : ℕ) (f : LevelHeckeAlgebra ℚ J) :
    satakeRingHom I r f = AddMonoidAlgebra.ofCoeff
      (satakeTransform (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e r (J := J) I f) :=
  satakeSum_eq I r f

end Langlands.Shimura.KottwitzLocal

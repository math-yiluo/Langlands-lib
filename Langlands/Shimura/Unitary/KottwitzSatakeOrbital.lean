import Langlands.Shimura.LevelHeckeBasis
import Langlands.Shimura.Unitary.KottwitzSatakeConvolution
import Langlands.Shimura.Unitary.KottwitzSatakeWeylPoints
import Mathlib.Algebra.BigOperators.Finprod

/-! # Weyl transport on the zero Iwasawa fibre -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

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

theorem IsCocharacterPoint.unique (hn : 0 < n) {a : Cocharacter E n} {t s : G}
    (ht : IsCocharacterPoint hΦ C e a t) (hs : IsCocharacterPoint hΦ C e a s) :
    t = s := by
  apply pointMatrices_injective C e hn
  funext i
  rw [cocharacterPoint_coordinates hΦ C e ht, cocharacterPoint_coordinates hΦ C e hs]

private theorem cocharacterPoint_one : IsCocharacterPoint hΦ C e 0 (1 : G) := by
  refine ⟨by simp, fun x => ?_⟩
  simp [cocharExtend]

private theorem cocharacterPoint_mul {a b : Cocharacter E n} {t s : G}
    (ht : IsCocharacterPoint hΦ C e a t) (hs : IsCocharacterPoint hΦ C e b s) :
    IsCocharacterPoint hΦ C e (a + b) (t * s) := by
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨?_, fun x => ?_⟩
  · rw [map_mul, Units.val_mul, map_mul, ht.1, hs.1, Prod.fst_add, zpow_add₀ hp]
  · rw [pointMatrices_mul, ht.2 x, hs.2 x, Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← zpow_add₀ hp]
    congr 1
    simp only [cocharExtend, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> ring

theorem IsCocharacterPoint.inv {a : Cocharacter E n} {t : G}
    (ht : IsCocharacterPoint hΦ C e a t) : IsCocharacterPoint hΦ C e (-a) t⁻¹ := by
  refine ⟨?_, fun x => ?_⟩
  · rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, ht.1, Prod.fst_neg, zpow_neg]
  · rw [cocharacterPoint_inverse hΦ C e ht]
    congr 1
    funext k
    simp only [labelledExponent, Equiv.symm_apply_apply]
    congr 1
    simp only [cocharExtend, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]
    split_ifs <;> ring

theorem IsCocharacterPoint.commute_of_diagonal (hn : 0 < n)
    {a : Cocharacter E n} {s t : G} (hs : IsCocharacterPoint hΦ C e a s)
    (ht : ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d) : Commute s t := by
  apply pointMatrices_injective C e hn
  funext i
  obtain ⟨d, hd⟩ := ht i
  rw [pointMatrices_mul, pointMatrices_mul, cocharacterPoint_coordinates hΦ C e hs, hd,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

private theorem IsWeylPoint.inv {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g : G}
    (hg : IsWeylPoint hΦ C e s g) :
    IsWeylPoint hΦ C e (fun τ => (s τ)⁻¹) g⁻¹ := by
  intro i
  let π := labelledWeylInverse hΦ s i
  have hπ : labelledWeylInverse hΦ (fun τ => (s τ)⁻¹) i = π⁻¹ := by
    dsimp only [π, labelledWeylInverse]
    generalize (cmFactorEmbeddingEquiv Φ hΦ).symm i = x
    obtain ⟨τ, b⟩ := x
    cases b
    · change Fin.revPerm * s τ * Fin.revPerm =
        (Fin.revPerm * (s τ).symm * Fin.revPerm)⁻¹
      ext k
      simp [mul_inv_rev, Equiv.Perm.mul_apply]
    · rfl
  rw [hπ]
  have hprod : (π⁻¹).permMatrix (PadicAlgCl p) * π.permMatrix (PadicAlgCl p) = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  calc
    _ = 1 * pointMatrices C e g⁻¹ i := (Matrix.one_mul _).symm
    _ = (π⁻¹).permMatrix (PadicAlgCl p) * π.permMatrix (PadicAlgCl p) *
        pointMatrices C e g⁻¹ i := by rw [hprod]
    _ = _ := by rw [Matrix.mul_assoc, ← hg i, pointMatrices_mul_inv, Matrix.mul_one]

variable {J : Subgroup (σ.rationalInvolution.Points S)}
variable (I : IwasawaExponents (σ := σ) (c := c) (θ := θ) (S := S) hΦ C e J)

theorem IwasawaExponents.exponent_smul_cocharacter {a : Cocharacter E n} {t : G}
    (ht : IsCocharacterPoint hΦ C e a t) (q : G ⧸ J) :
    I.exponent (t • q) = a + I.exponent q := by
  have h : IsUpperUnipotent C e (1 : G) :=
    ⟨map_one μ, by simp, fun i k l h => by simp [Matrix.one_apply_ne h.ne']⟩
  simpa only [mul_one] using I.exponent_smul ht h q

/-- The cosets whose Iwasawa exponent is zero. -/
abbrev IwasawaExponents.zeroFibre := {q : G ⧸ J // I.exponent q = 0}

theorem IwasawaExponents.exists_upperUnipotent_of_exponent_zero (hn : 0 < n)
    (q : I.zeroFibre) : ∃ t : G, IsUpperUnipotent C e t ∧ (t : G ⧸ J) = q.val := by
  obtain ⟨s, t, hs, ht, hq⟩ := (I.exponent_spec q.val 0).mp q.property
  have h : s = 1 := hs.unique hn cocharacterPoint_one
  exact ⟨t, ht, by simpa only [h, one_mul] using hq.symm⟩

private theorem IwasawaExponents.exists_exponentCorrection (q : G ⧸ J) :
    ∃ t : G, IsCocharacterPoint hΦ C e (-I.exponent q) t := by
  obtain ⟨t, _, ht, _, _⟩ := (I.exponent_spec q (I.exponent q)).mp rfl
  exact ⟨t⁻¹, ht.inv⟩

private def IwasawaExponents.exponentCorrection (q : G ⧸ J) : G :=
  Classical.choose (I.exists_exponentCorrection q)

private theorem IwasawaExponents.exponentCorrection_spec (q : G ⧸ J) :
    IsCocharacterPoint hΦ C e (-I.exponent q) (I.exponentCorrection q) :=
  Classical.choose_spec (I.exists_exponentCorrection q)

/-- Translate a coset to exponent zero by its opposite diagonal point. -/
def IwasawaExponents.normalizeExponent (q : G ⧸ J) : I.zeroFibre :=
  ⟨I.exponentCorrection q • q, by
    rw [I.exponent_smul_cocharacter (I.exponentCorrection_spec q), neg_add_cancel]⟩

private theorem IwasawaExponents.normalizeExponent_eq_self (hn : 0 < n) (q : I.zeroFibre) :
    I.normalizeExponent q.val = q := by
  have h := I.exponentCorrection_spec q.val
  rw [q.property, neg_zero] at h
  have h1 := h.unique hn cocharacterPoint_one
  apply Subtype.ext
  simp [normalizeExponent, h1]

private theorem IwasawaExponents.normalizeExponent_smul (hn : 0 < n)
    {a : Cocharacter E n} {t : G} (ht : IsCocharacterPoint hΦ C e a t) (q : G ⧸ J) :
    I.normalizeExponent (t • q) = I.normalizeExponent q := by
  have h := cocharacterPoint_mul (I.exponentCorrection_spec (t • q)) ht
  rw [I.exponent_smul_cocharacter ht, neg_add_rev, add_assoc, neg_add_cancel, add_zero] at h
  have he := h.unique hn (I.exponentCorrection_spec q)
  apply Subtype.ext
  change I.exponentCorrection (t • q) • (t • q) = I.exponentCorrection q • q
  rw [smul_smul, he]

private theorem IwasawaExponents.normalizeExponent_smul_weyl (hn : 0 < n)
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g : G} (hg : IsWeylPoint hΦ C e s g)
    (q : G ⧸ J) :
    I.normalizeExponent (g • (I.normalizeExponent q).val) =
      I.normalizeExponent (g • q) := by
  have h := IsWeylPoint.conj_cocharacterPoint hΦ C e hg (I.exponentCorrection_spec q)
  rw [← I.normalizeExponent_smul hn h (g • q)]
  congr 1
  change g • (I.exponentCorrection q • q) =
    (g * I.exponentCorrection q * g⁻¹) • (g • q)
  rw [smul_smul, smul_smul]
  simp [mul_assoc]

/-- The permutation of the zero Iwasawa fibre given by a Weyl lift followed
by diagonal translation to exponent zero. -/
def IwasawaExponents.zeroFibreWeylEquiv (hn : 0 < n)
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g : G} (hg : IsWeylPoint hΦ C e s g) :
    I.zeroFibre ≃ I.zeroFibre where
  toFun q := I.normalizeExponent (g • q.val)
  invFun q := I.normalizeExponent (g⁻¹ • q.val)
  left_inv q := by
    change I.normalizeExponent (g⁻¹ • (I.normalizeExponent (g • q.val)).val) = q
    rw [I.normalizeExponent_smul_weyl hn hg.inv, inv_smul_smul,
      I.normalizeExponent_eq_self hn]
  right_inv q := by
    change I.normalizeExponent (g • (I.normalizeExponent (g⁻¹ • q.val)).val) = q
    rw [I.normalizeExponent_smul_weyl hn hg, smul_inv_smul,
      I.normalizeExponent_eq_self hn]

section OrbitalValue

variable {H : Type*} [Group H] {L : Subgroup H}

/-- The value of a spherical Hecke function on a conjugate of `t`, indexed
by the right-level coset of the conjugating element. -/
def orbitalValue (f : LevelHeckeAlgebra ℚ L) (t : H) (q : H ⧸ L) : ℚ :=
  Quotient.liftOn' q (fun g => f.val ((g⁻¹ * t * g : H) : H ⧸ L)) (fun g h hgh => by
    let l : L := ⟨g⁻¹ * h, QuotientGroup.leftRel_apply.mp hgh⟩
    have hh : h = g * l.val := by change h = g * (g⁻¹ * h); group
    rw [hh]
    have hcoset : ((g * l.val)⁻¹ * t * (g * l.val) : H) =
        (l.val)⁻¹ * (g⁻¹ * t * g) * l.val := by group
    rw [hcoset]
    have he : (((l.val)⁻¹ * (g⁻¹ * t * g) * l.val : H) : H ⧸ L) =
        (((l.val)⁻¹ * (g⁻¹ * t * g) : H) : H ⧸ L) := by
      apply QuotientGroup.eq.mpr
      convert L.inv_mem l.property using 1
      group
    rw [he]
    change f.val ((g⁻¹ * t * g : H) : H ⧸ L) =
      f.val ((l⁻¹ : L) • ((g⁻¹ * t * g : H) : H ⧸ L))
    exact (apply_smul_of_mem_fixedVectors f.property l⁻¹ _).symm)

@[simp] theorem orbitalValue_mk (f : LevelHeckeAlgebra ℚ L) (t g : H) :
    orbitalValue f t (g : H ⧸ L) = f.val ((g⁻¹ * t * g : H) : H ⧸ L) := rfl

theorem orbitalValue_smul (f : LevelHeckeAlgebra ℚ L) (t g : H) (q : H ⧸ L) :
    orbitalValue f t (g • q) = orbitalValue f (g⁻¹ * t * g) q := by
  induction q using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, orbitalValue_mk, orbitalValue_mk]
    congr 1
    congr 1
    group

end OrbitalValue

/-- Conjugation of a diagonal element by a Weyl lift transports its orbital
integrand by the associated permutation of the zero Iwasawa fibre. -/
theorem orbitalValue_zeroFibreWeylEquiv (hn : 0 < n)
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t : G}
    (hg : IsWeylPoint hΦ C e s g) (ht : ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d)
    (f : LevelHeckeAlgebra ℚ J) (q : I.zeroFibre) :
    orbitalValue f (g * t * g⁻¹) ((I.zeroFibreWeylEquiv hn hg) q).val =
      orbitalValue f t q.val := by
  let b := I.exponentCorrection (g • q.val)
  have hb := IsWeylPoint.conj_cocharacterPoint hΦ C e hg.inv
    (I.exponentCorrection_spec (g • q.val))
  have hc : Commute (g⁻¹ * b * g) t := hb.commute_of_diagonal hn ht
  change orbitalValue f (g * t * g⁻¹) (b • (g • q.val)) = _
  rw [orbitalValue_smul, orbitalValue_smul]
  congr 1
  calc
    g⁻¹ * (b⁻¹ * (g * t * g⁻¹) * b) * g = (g⁻¹ * b * g)⁻¹ * t * (g⁻¹ * b * g) := by
      group
    _ = t := by rw [mul_assoc, ← hc.eq, ← mul_assoc, inv_mul_cancel, one_mul]

/-- The sum of the orbital integrand over the zero Iwasawa fibre is invariant
under conjugating the diagonal element by a Weyl lift. -/
theorem finsum_orbitalValue_weyl (hn : 0 < n)
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t : G}
    (hg : IsWeylPoint hΦ C e s g) (ht : ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d)
    (f : LevelHeckeAlgebra ℚ J) :
    (∑ᶠ q : I.zeroFibre, orbitalValue f (g * t * g⁻¹) q.val) =
      ∑ᶠ q : I.zeroFibre, orbitalValue f t q.val := by
  rw [← finsum_comp_equiv (I.zeroFibreWeylEquiv hn hg)
    (f := fun q => orbitalValue f (g * t * g⁻¹) q.val)]
  exact congrArg finsum (funext (orbitalValue_zeroFibreWeylEquiv I hn hg ht f))

end Langlands.Shimura.KottwitzLocal

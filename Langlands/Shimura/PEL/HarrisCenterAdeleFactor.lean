import Langlands.Shimura.PEL.HarrisFormArithmeticStatement
import Langlands.Global.AdelicFunctoriality.QuadraticFiniteAdeleNorm
import Langlands.Global.AdelicFunctoriality.FiniteAdeleTensorEquiv
import Langlands.Global.AdelicFunctoriality.IdeleClassNormIndexReduction
import Langlands.Global.RationalAdelicLattice

/-! # Normalized integral idele factors of the Harris center -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.Algebra
open scoped TensorProduct NumberField

namespace Langlands.Shimura.PEL

open Global Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global Langlands.GroupScheme.SU3Root

variable {E F : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]

local notation "Af" => FiniteAdeles ℚ
local notation "CF" => (Af ⊗[ℚ] F)

private theorem harrisFiniteCenter_tensorEquiv_conj (x : CF) :
    finiteAdeleTensorEquiv ℚ F (harrisFiniteCenterConjugation (E := E) x) =
      finiteAdeleEquiv (conjugation E F).toRingEquiv (finiteAdeleTensorEquiv ℚ F x) := by
  have h := conjugation_unique E F (cmConjugation E F) (cmConjugation_ne_one E F)
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c a =>
    simp only [harrisFiniteCenterConjugation, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply, h, finiteAdeleTensorEquiv_tmul,
      map_mul, finiteAdeleEquiv_diagonal]
    have he : finiteAdeleEquiv (conjugation E F).toRingEquiv
        (finiteAdeleInclusion (K := ℚ) (L := F) c) = finiteAdeleInclusion c :=
      IdeleGaloisDescentProof.finiteAdeleEquiv_finiteAdeleInclusion
        ((conjugation E F).restrictScalars ℚ) c
    rw [he]
    rfl

private theorem harrisCenter_finiteNorm (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    ∃ (c : Afˣ) (z : FiniteIdeles F),
      algebraMap E (FiniteAdeles E) (a.val : E) =
        finiteAdeleInclusion (K := ℚ) (L := E) (c : Af) *
          finiteAdeleNorm (K := E) (z : FiniteAdeles F) := by
  obtain ⟨c, z, hz⟩ := a.property.2
  let e := finiteAdeleTensorEquiv ℚ F
  let w := Units.map e.toMonoidHom z
  refine ⟨c, w, IdeleGaloisDescentProof.finiteAdeleInclusion_injective (E := F) ?_⟩
  have h := congrArg e hz
  have hleft : e ((1 : Af) ⊗ₜ[ℚ] algebraMap E F (a.val : E)) =
      finiteAdeleInclusion (algebraMap E (FiniteAdeles E) (a.val : E)) := by
    rw [finiteAdeleInclusion_diagonal]
    simp [e]
  have hscalar : e (algebraMap Af CF (c : Af)) =
      finiteAdeleInclusion (K := ℚ) (L := F) (c : Af) := by
    change e ((c : Af) ⊗ₜ[ℚ] (1 : F)) = _
    simp [e]
  have hconj := harrisFiniteCenter_tensorEquiv_conj (E := E) (z : CF)
  change e (harrisFiniteCenterConjugation (E := E) (z : CF)) =
    finiteAdeleEquiv (conjugation E F).toRingEquiv (w : FiniteAdeles F) at hconj
  rw [map_mul, map_mul, hleft, hscalar, hconj, mul_assoc] at h
  change _ = finiteAdeleInclusion (K := ℚ) (L := F) (c : Af) *
    ((w : FiniteAdeles F) * finiteAdeleEquiv (conjugation E F).toRingEquiv (w : FiniteAdeles F)) at h
  rw [← finiteAdeleInclusion_norm_quadratic w] at h
  rw [map_mul, finiteAdeleInclusion_tower]
  exact h

private theorem finite_inclusion_mem_integralIdeles (u : Afˣ)
    (h : (u : Af) ∈ integralFiniteAdeles ℚ) (hi : (↑u⁻¹ : Af) ∈ integralFiniteAdeles ℚ) :
    ideleInclusion (K := ℚ) (L := E) (finiteIdelesInclusion ℚ u) ∈ integralIdeles E := by
  intro v
  let p := v.under (𝓞 ℚ)
  have h₁ : Valued.v ((u : Af) p) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 ℚ) ℚ p).mp ((mem_integralFiniteAdeles ℚ _).mp h p)
  have h₂ : Valued.v ((↑u⁻¹ : Af) p) ≤ 1 :=
    (mem_adicCompletionIntegers (𝓞 ℚ) ℚ p).mp ((mem_integralFiniteAdeles ℚ _).mp hi p)
  have hmul : (u : Af) p * (↑u⁻¹ : Af) p = 1 := by
    change ((u : Af) * (↑u⁻¹ : Af)) p = 1
    rw [Units.mul_inv]
    rfl
  have hval : Valued.v ((u : Af) p) = 1 := by
    have h₃ := congrArg Valued.v hmul
    rw [map_mul, map_one] at h₃
    rw [eq_inv_of_mul_eq_one_right h₃] at h₂
    have ht : 0 < Valued.v ((u : Af) p) := zero_lt_iff.mpr (left_ne_zero_of_mul_eq_one h₃)
    exact le_antisymm h₁ ((inv_le_one₀ ht).mp h₂)
  change Valued.v (finiteAdeleInclusion (K := ℚ) (L := E) (u : Af) v) = 1
  rw [finiteAdeleInclusion_apply, FiniteExtension.valuation_completionMap, hval, one_pow]

private theorem exists_square_infinitePart (a : Eˣ) (ha : ∀ τ : E →+* ℝ, 0 < τ (a : E)) :
    ∃ x : (InfiniteAdeles E)ˣ, (x : InfiniteAdeles E) ^ 2 =
      ((diagonalUnits E a : Ideles E) : Adeles E).1 := by
  let h (v : NumberField.InfinitePlace E) := IsTotallyReal.isReal v
  let e (v : NumberField.InfinitePlace E) := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal (h v)
  let t (v : NumberField.InfinitePlace E) := v.embedding_of_isReal (h v) (a : E)
  let x : (InfiniteAdeles E)ˣ := MulEquiv.piUnits.symm fun v =>
    Units.map (e v).symm.toMonoidHom
      (Units.mk0 (√(t v)) (Real.sqrt_pos.mpr (ha (v.embedding_of_isReal (h v)))).ne')
  refine ⟨x, funext fun v => (e v).injective ?_⟩
  change e v ((e v).symm (√(t v)) ^ 2) = e v (algebraMap E v.Completion (a : E))
  rw [map_pow, (e v).apply_symm_apply, Real.sq_sqrt (ha (v.embedding_of_isReal (h v))).le]
  change t v = NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal (h v)
    ((WithAbs.toAbs v.1 (a : E)) : v.Completion)
  rw [NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe]
  rfl

/-- A central form has a factorization of its actual principal idele by a
positive rational, an integral idele and an idele norm. -/
structure HarrisCenterIntegralFactor (a : HarrisLocallyStandardCenter (E := E) (F := F)) where
  rational : ℚˣ
  positive : 0 < (rational : ℚ)
  integral : integralIdeles E
  preimage : Ideles F
  equation : diagonalUnits E a.val =
    diagonalUnits E (Units.map (algebraMap ℚ E).toMonoidHom rational) *
      (integral : Ideles E) * ideleNorm (K := E) preimage

/-- Normalize the rational finite idele and add the square root of the
positive infinite part to the chosen norm preimage. -/
def harrisCenterIntegralFactor (a : HarrisLocallyStandardCenter (E := E) (F := F)) :
    HarrisCenterIntegralFactor a := by
  classical
  letI : FiniteDimensional E F :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two E F)
  apply Classical.choice
  obtain ⟨c, z, hz⟩ := harrisCenter_finiteNorm a
  obtain ⟨r, hr, u, ui, hu, hui, huui, hc⟩ := RationalLattice.exists_pos_rat_mul_unit (c : Af) c.isUnit
  let r₀ := Units.mk0 r hr.ne'
  let rE := Units.map (algebraMap ℚ E).toMonoidHom r₀
  let u₀ : Afˣ := ⟨u, ui, huui, (mul_comm ui u).trans huui⟩
  let uE : integralIdeles E :=
    ⟨ideleInclusion (K := ℚ) (L := E) (finiteIdelesInclusion ℚ u₀),
      finite_inclusion_mem_integralIdeles u₀ hu hui⟩
  have hpos : ∀ τ : E →+* ℝ, 0 < τ ((a.val / rE : Eˣ) : E) := by
    intro τ
    rw [Units.val_div_eq_div_val, div_eq_mul_inv]
    change 0 < τ ((a.val : E) * (algebraMap ℚ E r)⁻¹)
    rw [map_mul, map_inv₀, τ.map_rat_algebraMap]
    exact mul_pos (a.property.1 τ)
      (inv_pos.mpr (by rw [eq_ratCast (algebraMap ℚ ℝ) r]; exact_mod_cast hr))
  obtain ⟨x, hx⟩ := exists_square_infinitePart (a.val / rE) hpos
  let y := finiteIdelesInclusion F z * ideleInclusion (K := E) (L := F) (infiniteIdelesInclusion E x)
  refine ⟨⟨r₀, hr, uE, y, ?_⟩⟩
  dsimp only [y]
  rw [map_mul, ideleNorm_ideleInclusion, Algebra.IsQuadraticExtension.finrank_eq_two]
  apply Units.ext
  apply Prod.ext
  · let π : Ideles E →* (InfiniteAdeles E)ˣ :=
      (MonoidHom.fst _ _).comp (ideleProductEquiv E).toMonoidHom
    have hu : π (uE : Ideles E) = 1 := by
      apply Units.ext
      change infiniteAdeleMap (algebraMap ℚ E) (1 : InfiniteAdeles ℚ) = 1
      exact map_one _
    have hn : π (ideleNorm (K := E) (finiteIdelesInclusion F z)) = 1 := by
      apply Units.ext
      change infiniteAdeleNorm (K := E) (L := F) (1 : InfiniteAdeles F) = 1
      exact map_one _
    have hxπ : π (infiniteIdelesInclusion E x) = x := Units.ext rfl
    change (π (diagonalUnits E a.val) : InfiniteAdeles E) =
      (π (diagonalUnits E rE * (uE : Ideles E) *
        (ideleNorm (K := E) (finiteIdelesInclusion F z) * infiniteIdelesInclusion E x ^ 2)) :
          InfiniteAdeles E)
    rw [map_mul, map_mul, map_mul, map_pow, hu, hn, hxπ, mul_one, one_mul, Units.val_mul,
      Units.val_pow_eq_pow_val, hx]
    change (π (diagonalUnits E a.val) : InfiniteAdeles E) =
      (π (diagonalUnits E rE) : InfiniteAdeles E) *
        (π (diagonalUnits E (a.val / rE)) : InfiniteAdeles E)
    rw [← Units.val_mul, ← map_mul, ← map_mul]
    have hd : rE * (a.val / rE) = a.val := by rw [mul_comm, div_mul_cancel]
    rw [hd]
  · change algebraMap E (FiniteAdeles E) (a.val : E) =
      algebraMap E (FiniteAdeles E) (rE : E) *
        finiteAdeleInclusion (K := ℚ) (L := E) u *
          (finiteAdeleNorm (K := E) (z : FiniteAdeles F) * 1 ^ 2)
    rw [one_pow, mul_one, hz, hc, map_mul, finiteAdeleInclusion_diagonal]
    rfl

end Langlands.Shimura.PEL

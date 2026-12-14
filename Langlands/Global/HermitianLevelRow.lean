import Langlands.Global.HermitianFrameRow

/-! # Trace coordinates on Hermitian levels and their rational frequencies -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Langlands.Shimura Langlands.Algebra Module
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {r : ℕ} {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (c : Basis (Fin r) ℚ (rationalLevels σ))

local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] B
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))

/-- The rational row of a symmetric frequency, allowing zero. -/
def levelFrequencyRow : rationalLevels σ ≃ RatRow ℚ r :=
  c.equivFun.toEquiv.trans (rationalRow r)

theorem levelFrequencyRow_zero : levelFrequencyRow σ c 0 = 0 := by
  ext i j
  change c.equivFun 0 j = 0
  rw [map_zero]; rfl

/-- Regard a symmetric unit as a rational level. -/
def frequencyLevel (t : symmetricFrequency σ) : rationalLevels σ :=
  ⟨t.val.val, sub_eq_zero.mpr t.property⟩

theorem frequencyLevel_ne_zero [Nontrivial B] (t : symmetricFrequency σ) :
    frequencyLevel σ t ≠ 0 := fun h => Units.ne_zero t.val (congrArg Subtype.val h)

theorem frequencyLevel_injective : Function.Injective (frequencyLevel σ) := by
  intro t u he
  exact Subtype.ext (Units.ext (congrArg Subtype.val he))

section Units
variable [Nontrivial B]

/-- When all nonzero symmetric elements are units, they index precisely
all nonzero rows in the rational dual of the level space. -/
def nonzeroFrequencyEquiv (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) :
    symmetricFrequency σ ≃ {C : RatRow ℚ r // C ≠ 0} := by
  refine Equiv.ofBijective (fun t => ⟨levelFrequencyRow σ c (frequencyLevel σ t), ?_⟩) ⟨?_, ?_⟩
  · intro h
    exact frequencyLevel_ne_zero σ t ((levelFrequencyRow σ c).injective (h.trans
      (levelFrequencyRow_zero σ c).symm))
  · intro t u h
    exact frequencyLevel_injective σ ((levelFrequencyRow σ c).injective (congrArg Subtype.val h))
  · rintro ⟨C, hC⟩
    obtain ⟨t, rfl⟩ := (levelFrequencyRow σ c).surjective C
    have ht : t ≠ 0 := fun h => hC (h ▸ levelFrequencyRow_zero σ c)
    let v := (hu t ht).unit
    have hv : (v : B) = t := (hu t ht).unit_spec
    have hσ : σ (v : B) = v := by rw [hv]; exact sub_eq_zero.mp t.property
    exact ⟨⟨v, hσ⟩, Subtype.ext (congrArg (levelFrequencyRow σ c) (Subtype.ext hv))⟩

end Units

section Extension
variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The coordinates of a level are the regular traces against the chosen basis. -/
def traceLevelTuple (u : R ⊗[ℚ] B) : Fin r → R := fun i =>
  regularTrace R (R ⊗[ℚ] B) ((1 ⊗ₜ[ℚ] (c i : B)) * u)

theorem traceLevelTuple_dot (u : R ⊗[ℚ] B) (t : rationalLevels σ) :
    regularTrace R (R ⊗[ℚ] B) ((1 ⊗ₜ[ℚ] (t : B)) * u) =
      ∑ i, traceLevelTuple σ c R u i * algebraMap ℚ R (c.equivFun t i) := by
  have ht : (t : B) = ∑ i, c.repr t i • (c i : B) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using (congrArg (rationalLevels σ).subtype (c.sum_repr t)).symm
  conv_lhs => rw [ht, TensorProduct.tmul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul', smul_mul_assoc, LinearMap.map_smul_of_tower,
    _root_.Algebra.smul_def, mul_comm, Basis.equivFun_apply]
  rfl

end Extension

/-- The adelic row recording the real and finite values of the Hermitian form. -/
def frameLevelRow (a : rationalLevels σ) (x : Z) : RowVector ℚ r :=
  joinRow r (traceLevelTuple σ c ℝ (realFrameValue σ a x.1),
    traceLevelTuple σ c Af (finiteFrameValue σ a x.2))

theorem frameLevelRow_character (a : rationalLevels σ) (x : Z) (t : symmetricFrequency σ) :
    pairingCharacter ℚ (standardCharacter ℚ) r (levelFrequencyRow σ c (frequencyLevel σ t))
      (frameLevelRow σ c a x) = (adelicFramePhase σ a t x : ℂ) := by
  let u := realFrameValue σ a x.1
  let v := finiteFrameValue σ a x.2
  let y := frequencyLevel σ t
  change standardCharacter ℚ (∑ i, joinAdele (traceLevelTuple σ c ℝ u i, traceLevelTuple σ c Af v i) *
    algebraMap ℚ (Adeles ℚ) (c.equivFun y i)) = _
  rw [← joinAdele_dot, ← traceLevelTuple_dot, ← traceLevelTuple_dot, joinAdele_character]
  rfl

section Simple
variable [Module.Finite ℚ B] [IsSimpleRing B]

/-- Trace duality restricted to the symmetric subspace. -/
def levelTraceMap : rationalLevels σ →ₗ[ℚ] Dual ℚ (rationalLevels σ) where
  toFun x := (regularTraceDual ℚ B x).comp (rationalLevels σ).subtype
  map_add' x y := by ext t; simp
  map_smul' k x := by ext t; simp

theorem levelTraceMap_injective : Function.Injective (levelTraceMap σ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  change (x : B) = 0
  apply (regularTraceForm_nondegenerate ℚ B).1
  intro y
  have hxσ : σ (x : B) = x := sub_eq_zero.mp x.property
  let t : rationalLevels σ := ⟨y + σ y, sub_eq_zero.mpr (by
    change σ (y + σ y) = y + σ y
    rw [σ.apply_add, σ.apply_apply, add_comm])⟩
  have h : regularTrace ℚ B ((x : B) * (y + σ y)) = 0 := DFunLike.congr_fun hx t
  have ht : regularTrace ℚ B ((x : B) * σ y) = regularTrace ℚ B ((x : B) * y) := by
    rw [← σ.regularTrace_apply_involution, σ.apply_mul, σ.apply_apply, hxσ,
      regularTrace_mul_comm ℚ B y]
  rw [mul_add, map_add, ht, ← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

/-- On rational symmetric elements the trace coordinates are a linear equivalence. -/
def levelTraceCoordinates : rationalLevels σ ≃ₗ[ℚ] (Fin r → ℚ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (levelTraceMap σ) (levelTraceMap_injective σ)
    Subspace.dual_finrank_eq.symm).trans c.dualBasis.equivFun

theorem levelTraceCoordinates_apply (x : rationalLevels σ) (i : Fin r) :
    levelTraceCoordinates σ c x i = regularTrace ℚ B ((c i : B) * x) := by
  rw [levelTraceCoordinates, LinearEquiv.trans_apply, Basis.equivFun_apply, Basis.dualBasis_repr,
    regularTrace_mul_comm ℚ B (c i : B)]
  rfl

theorem traceLevelTuple_rational (R : Type) [CommRing R] [Algebra ℚ R]
    (x : rationalLevels σ) (i : Fin r) :
    traceLevelTuple σ c R (1 ⊗ₜ[ℚ] (x : B)) i = algebraMap ℚ R (levelTraceCoordinates σ c x i) := by
  rw [traceLevelTuple, Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul,
    levelTraceCoordinates_apply]

theorem frameLevelRow_of_level (a : rationalLevels σ) (x : Z) (t : rationalLevels σ)
    (hr : realFrameValue σ a x.1 = realLevel σ t)
    (hf : finiteFrameValue σ a x.2 = finiteLevel σ t) :
    frameLevelRow σ c a x = ratRow ℚ r (rationalRow r (levelTraceCoordinates σ c t)) := by
  rw [frameLevelRow, hr, hf, realLevel, finiteLevel]
  ext i j
  change joinAdele (traceLevelTuple σ c ℝ (1 ⊗ₜ[ℚ] (t : B)) j,
    traceLevelTuple σ c Af (1 ⊗ₜ[ℚ] (t : B)) j) =
    algebraMap ℚ (Adeles ℚ) (levelTraceCoordinates σ c t j)
  rw [traceLevelTuple_rational, traceLevelTuple_rational, joinAdele_rational]

end Simple

end Langlands.Global.WeilSiegel

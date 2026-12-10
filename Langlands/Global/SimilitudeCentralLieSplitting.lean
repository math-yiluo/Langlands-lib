import Langlands.Algebra.CentralSimpleTraceFunctional
import Langlands.Global.SimilitudeSecondKindCenter
import Langlands.Shimura.Unitary.RationalTrace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # The trace-orthogonal central splitting of a rational similitude Lie algebra -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Algebra Langlands.CentralSimple
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B]

local notation "E" => RationalCenter B
local notation "C" => Subalgebra.toSubmodule (Subalgebra.center ℚ B)

/-- The orthogonal complement of the center for the rational regular trace form. -/
def rationalCenterTraceOrthogonal (B : Type) [Ring B] [Algebra ℚ B] : Submodule ℚ B :=
  (regularTraceForm ℚ B).orthogonal (Subalgebra.center ℚ B).toSubmodule

variable [FiniteDimensional ℚ B] [IsSimpleRing B]

/-- The rational regular trace on the center is the field trace scaled by the dimension of
the algebra over its center. -/
theorem regularTrace_rationalCenter (z : E) :
    regularTrace ℚ B (z : B) = (Module.finrank E B : ℚ) * _root_.Algebra.trace ℚ E z := by
  let b := Module.finBasis ℚ E
  let c := Module.finBasis E B
  change LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (algebraMap E B z)) = _
  rw [LinearMap.trace_eq_matrix_trace _ (b.smulTower c), _root_.Algebra.toMatrix_lmul_eq,
    _root_.Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.trace_blockDiagonal,
    ← _root_.Algebra.trace_eq_matrix_trace b]
  simp [nsmul_eq_mul]

/-- The center and its regular-trace orthogonal complement span the rational algebra. -/
theorem isCompl_rationalCenter_traceOrthogonal :
    IsCompl C (rationalCenterTraceOrthogonal B) := by
  apply (regularTraceForm ℚ B).isCompl_orthogonal_of_restrict_nondegenerate
    (regularTraceForm_isSymm ℚ B).isRefl
  have hdim : (Module.finrank E B : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := B)).ne'
  have hleft : ((regularTraceForm ℚ B).restrict C).SeparatingLeft := by
    intro x hx
    change (x : E) = 0
    apply (traceForm_nondegenerate ℚ E).1
    intro y
    have h := regularTrace_rationalCenter (B := B) (Mul.mul (α := E) x y)
    exact (mul_eq_zero.mp (h.symm.trans (hx y))).resolve_left hdim
  exact ⟨hleft, fun x hx => hleft x fun y =>
    ((regularTraceForm_isSymm ℚ B).restrict C).eq x y ▸ hx y⟩

/-- Orthogonality to all central elements is equivalent to vanishing reduced trace. -/
theorem mem_rationalCenterTraceOrthogonal_iff (x : B) :
    x ∈ rationalCenterTraceOrthogonal B ↔ reducedTraceLinear E B x = 0 := by
  let c := traceFunctionalConstant ℚ E B (regularTrace ℚ B)
  have htrace (z : B) : regularTrace ℚ B z =
      _root_.Algebra.trace ℚ E (c * reducedTraceLinear E B z) :=
    eq_trace_mul_reducedTrace ℚ E B _ (regularTrace_mul_comm ℚ B) z
  have hc : c ≠ 0 := by
    intro hc
    have h := htrace (1 : B)
    rw [hc, zero_mul, map_zero, regularTrace_one, Nat.cast_eq_zero] at h
    exact (Module.finrank_pos (R := ℚ) (M := B)).ne' h
  have hpair (z : E) : regularTraceForm ℚ B (z : B) x =
      _root_.Algebra.traceForm ℚ E (c * reducedTraceLinear E B x) z := by
    rw [regularTraceForm_apply, htrace]
    change _root_.Algebra.trace ℚ E (c * reducedTraceLinear E B (algebraMap E B z * x)) = _
    rw [← _root_.Algebra.smul_def, map_smul, smul_eq_mul, _root_.Algebra.traceForm_apply]
    congr 1
    ac_rfl
  change (∀ z ∈ C, regularTraceForm ℚ B z x = 0) ↔ _
  constructor
  · intro hx
    have h := (traceForm_nondegenerate ℚ E).1
      (c * reducedTraceLinear E B x) (fun z => (hpair z).symm.trans (hx z z.2))
    exact (mul_eq_zero.mp h).resolve_left hc
  · intro hx z hz
    rw [hpair (⟨z, hz⟩ : E), hx, mul_zero, map_zero, LinearMap.zero_apply]

variable (σ : AlgebraInvolution ℚ B)

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- The rational skew elements of the involution. -/
def rationalSkew : Submodule ℚ B :=
  LinearMap.ker (σ.linear + LinearMap.id)

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
theorem mem_rationalSkew_iff (x : B) : x ∈ σ.rationalSkew ↔ σ x = -x := by
  rw [rationalSkew, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  exact eq_neg_iff_add_eq_zero.symm

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- The skew elements orthogonal to the center for the rational regular trace pairing. -/
def rationalSpecialUnitaryLie : Submodule ℚ B :=
  σ.rationalSkew ⊓ rationalCenterTraceOrthogonal B

/-- The special unitary Lie subspace consists of the skew elements of reduced trace zero. -/
theorem mem_rationalSpecialUnitaryLie_iff (x : B) :
    x ∈ σ.rationalSpecialUnitaryLie ↔ σ x = -x ∧ reducedTraceLinear E B x = 0 := by
  rw [rationalSpecialUnitaryLie, Submodule.mem_inf, σ.mem_rationalSkew_iff,
    mem_rationalCenterTraceOrthogonal_iff]

/-- The involution preserves the orthogonal complement of the center. -/
theorem apply_mem_rationalCenterTraceOrthogonal {x : B}
    (hx : x ∈ rationalCenterTraceOrthogonal B) : σ x ∈ rationalCenterTraceOrthogonal B := by
  intro z hz
  rw [regularTraceForm_apply, ← σ.regularTrace_apply_involution (z * σ x),
    σ.apply_mul, σ.apply_apply, regularTrace_mul_comm]
  exact hx (σ z) (σ.apply_mem_center hz)

private theorem central_sup_specialUnitaryLie {L S : Submodule ℚ B} (hS : S ≤ C)
    (hL : ∀ x, x ∈ L ↔ x + σ x ∈ S) :
    (C ⊓ L) ⊔ σ.rationalSpecialUnitaryLie = L := by
  refine le_antisymm (sup_le inf_le_right ?_) ?_
  · intro x hx
    have hskew := (σ.mem_rationalSkew_iff x).mp hx.1
    exact (hL x).mpr (by rw [hskew, add_neg_cancel]; exact S.zero_mem)
  · intro x hx
    have hcompl := isCompl_rationalCenter_traceOrthogonal (B := B)
    have hspan : x ∈ C ⊔ rationalCenterTraceOrthogonal B := by
      rw [hcompl.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hspan
    have hzsum : z + σ z ∈ C := Submodule.add_mem _ hz (σ.apply_mem_center hz)
    have hwsum : w + σ w ∈ rationalCenterTraceOrthogonal B :=
      (rationalCenterTraceOrthogonal B).add_mem hw (σ.apply_mem_rationalCenterTraceOrthogonal hw)
    have hsum : (z + σ z) + (w + σ w) = x + σ x := by
      rw [← hzw, σ.apply_add]
      abel
    have hwcenter : w + σ w ∈ C := by
      rw [eq_sub_of_add_eq' hsum]
      exact Submodule.sub_mem _ (hS ((hL x).mp hx)) hzsum
    have hwzero : w + σ w = 0 := by
      have h : w + σ w ∈ C ⊓ rationalCenterTraceOrthogonal B := ⟨hwcenter, hwsum⟩
      simpa only [hcompl.inf_eq_bot, Submodule.mem_bot] using h
    have hzL : z ∈ L := (hL z).mpr (by
      rw [hwzero, add_zero] at hsum
      exact hsum.symm ▸ (hL x).mp hx)
    have hwskew : w ∈ σ.rationalSkew :=
      (σ.mem_rationalSkew_iff w).mpr (eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hwzero))
    exact Submodule.mem_sup.mpr ⟨z, ⟨hz, hzL⟩, w, ⟨hwskew, hw⟩, hzw⟩

/-- The similitude Lie algebra is the sum of its central subspace and its special unitary
Lie subspace. -/
theorem rationalCenter_sup_specialUnitaryLie_eq_lieAlgebra :
    (C ⊓ σ.lieAlgebra) ⊔ σ.rationalSpecialUnitaryLie = σ.lieAlgebra := by
  apply σ.central_sup_specialUnitaryLie (S := (1 : Submodule ℚ B))
  · intro z hz
    obtain ⟨q, rfl⟩ := Submodule.mem_one.mp hz
    exact (Subalgebra.center ℚ B).algebraMap_mem q
  · intro x
    change (∃ q : ℚ, x + σ x = algebraMap ℚ B q) ↔ x + σ x ∈ (1 : Submodule ℚ B)
    rw [Submodule.mem_one]
    exact exists_congr fun _ => eq_comm

/-- The rational skew subspace splits into the central skew subspace and the special unitary
Lie subspace. -/
theorem rationalCenter_sup_specialUnitaryLie_eq_rationalSkew :
    (C ⊓ σ.rationalSkew) ⊔ σ.rationalSpecialUnitaryLie = σ.rationalSkew := by
  apply σ.central_sup_specialUnitaryLie (S := ⊥) bot_le
  intro x
  rw [σ.mem_rationalSkew_iff, Submodule.mem_bot, eq_neg_iff_add_eq_zero, add_comm]

/-- The special unitary Lie subspace is disjoint from the center. -/
theorem disjoint_rationalCenter_specialUnitaryLie :
    Disjoint C σ.rationalSpecialUnitaryLie :=
  (isCompl_rationalCenter_traceOrthogonal (B := B)).disjoint.mono_right inf_le_right

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
private theorem hermitianTwist_apply_of_mem_rationalCenter (h : Bˣ) (hh : σ (h : B) = h)
    {z : B} (hz : z ∈ C) : σ.hermitianTwist h hh z = σ z :=
  congrArg (fun τ : AlgebraInvolution ℚ E => (τ ⟨z, hz⟩ : B))
    (σ.centerRestriction_hermitianTwist h hh)

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- A Hermitian twist preserves the central part of the similitude Lie algebra. -/
theorem rationalCenter_inf_lieAlgebra_hermitianTwist (h : Bˣ) (hh : σ (h : B) = h) :
    C ⊓ (σ.hermitianTwist h hh).lieAlgebra = C ⊓ σ.lieAlgebra := by
  ext z
  constructor <;> rintro ⟨hz, q, hq⟩ <;> refine ⟨hz, q, ?_⟩
  · rwa [σ.hermitianTwist_apply_of_mem_rationalCenter h hh hz] at hq
  · rwa [σ.hermitianTwist_apply_of_mem_rationalCenter h hh hz]

omit [FiniteDimensional ℚ B] [IsSimpleRing B] in
/-- A Hermitian twist preserves the central skew subspace. -/
theorem rationalCenter_inf_rationalSkew_hermitianTwist (h : Bˣ) (hh : σ (h : B) = h) :
    C ⊓ (σ.hermitianTwist h hh).rationalSkew = C ⊓ σ.rationalSkew := by
  ext z
  simp only [Submodule.mem_inf, mem_rationalSkew_iff]
  exact and_congr_right fun hz => by rw [σ.hermitianTwist_apply_of_mem_rationalCenter h hh hz]

end Langlands.Shimura.AlgebraInvolution

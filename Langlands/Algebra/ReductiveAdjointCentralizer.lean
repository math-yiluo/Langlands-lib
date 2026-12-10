import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Algebra.LinearLieSemisimplicity
import Mathlib.Algebra.Lie.Engel

/-! # Reductivity of semisimple adjoint centralizers -/

noncomputable section

open Function LieAlgebra LieModule LieSubmodule Module TensorProduct
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra

section Trace

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
  [LieModule K L M] [FiniteDimensional K M]

omit [CharZero K] [FiniteDimensional K L] [FiniteDimensional K M] in
private theorem traceForm_eq_zero_of_mem_nilpotentIdeal (I : LieIdeal K L)
    [LieModule.IsNilpotent I M] {x : L} (hx : x ∈ I) (y : L) :
    LieModule.traceForm K L M x y = 0 := by
  let F : End K M := toEnd K L M x * toEnd K L M y
  obtain ⟨k, hk⟩ := LieModule.IsNilpotent.nilpotent K I M
  have hlcs : I.lcs M k = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, I.coe_lcs_eq, hk]
    rfl
  have hstep {n : ℕ} {m : M} (hm : m ∈ I.lcs M n) : F m ∈ I.lcs M (n + 1) := by
    rw [I.lcs_succ]
    change ⁅x, ⁅y, m⁆⁆ ∈ _
    exact LieSubmodule.lie_mem_lie hx ((I.lcs M n).lie_mem hm)
  have hpow (m : M) (n : ℕ) : (F ^ n) m ∈ I.lcs M n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hstep ih
  have hn : IsNilpotent F := by
    refine ⟨k, LinearMap.ext fun m ↦ ?_⟩
    simpa only [hlcs, LieSubmodule.mem_bot, LinearMap.zero_apply] using hpow m k
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero

private theorem traceForm_eq_zero_of_mem_lie_radical_algClosed [IsAlgClosed K]
    {x : L} (hx : x ∈ ⁅(⊤ : LieIdeal K L), radical K L⁆) (y : L) :
    LieModule.traceForm K L M x y = 0 := by
  let I : LieIdeal K L := ⁅(⊤ : LieIdeal K L), radical K L⁆
  have : LieModule.IsNilpotent I M :=
    (LieModule.isNilpotent_iff_forall' (R := K)).mpr fun z : I ↦
      isNilpotent_toEnd_of_mem_lie_radical _ M rfl (z : L) z.2
  exact traceForm_eq_zero_of_mem_nilpotentIdeal I hx y

/-- In a finite-dimensional representation in characteristic zero, the bracket
of the Lie algebra with its solvable radical is orthogonal to the whole algebra
for the trace form. -/
theorem traceForm_eq_zero_of_mem_lie_radical
    {x : L} (hx : x ∈ ⁅(⊤ : LieIdeal K L), radical K L⁆) (y : L) :
    LieModule.traceForm K L M x y = 0 := by
  let A := AlgebraicClosure K
  let J := (radical K L).baseChange A
  obtain ⟨k, hk⟩ := IsSolvable.solvable K (radical K L)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  have hJ : IsSolvable J := (LieAlgebra.isSolvable_iff A J).mpr ⟨k, by
    rw [LieIdeal.derivedSeries_eq_bot_iff]
    change derivedSeriesOfIdeal A (A ⊗[K] L) k ((radical K L).baseChange A) = ⊥
    rw [derivedSeriesOfIdeal_baseChange, hk, LieSubmodule.baseChange_bot]⟩
  have hJr : J ≤ radical A (A ⊗[K] L) :=
    (LieIdeal.solvable_iff_le_radical A (A ⊗[K] L) J).mp hJ
  have hxA : (1 : A) ⊗ₜ[K] x ∈ ⁅(⊤ : LieIdeal A (A ⊗[K] L)), radical A (A ⊗[K] L)⁆ := by
    apply (LieSubmodule.mono_lie le_rfl hJr)
    change (1 : A) ⊗ₜ[K] x ∈ ⁅(⊤ : LieIdeal A (A ⊗[K] L)), (radical K L).baseChange A⁆
    rw [← LieSubmodule.baseChange_top, ← LieSubmodule.lie_baseChange]
    exact Submodule.tmul_mem_baseChange_of_mem 1 hx
  have h : LieModule.traceForm A (A ⊗[K] L) (A ⊗[K] M) (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y) = 0 :=
    traceForm_eq_zero_of_mem_lie_radical_algClosed hxA _
  apply (algebraMap K A).injective
  simpa only [LieModule.traceForm_baseChange, LinearMap.BilinForm.baseChange_tmul,
    mul_one, Algebra.smul_def, map_zero] using h

end Trace

section Centralizer

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L]

local notation "Z" => LieAlgebra.center K L
local notation "D" => LieAlgebra.derivedSeries K L 1
local notation "H(" s ")" => adjointCentralizer (K := K) s
local notation "π" => centerQuotientLieHom (K := K) (L := L)

/-- The trace form of the centralizer acting on the ambient Lie algebra by brackets. -/
def adjointCentralizerTraceForm (s : L) : LinearMap.BilinForm K (H(s)) :=
  LieModule.traceForm K (H(s)) L

omit [CharZero K] [FiniteDimensional K L] in
theorem adjointCentralizerTraceForm_apply (s : L) (x y : H(s)) :
    adjointCentralizerTraceForm s x y = killingForm K L (x : L) (y : L) :=
  rfl

variable [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)]

omit [CharZero K] in
/-- A centralizer vector orthogonal to the entire centralizer for the ambient
Killing form belongs to the ambient center. -/
theorem mem_center_of_adjointCentralizerTraceForm_eq_zero {s : L}
    (hs : (LieAlgebra.ad K L s).IsSemisimple) (x : H(s))
    (hx : ∀ y, adjointCentralizerTraceForm s x y = 0) : (x : L) ∈ Z := by
  have hcompl := isCompl_adjointCentralizer_range (K := K) hs
  have hzero (y : L) : killingForm K L (x : L) y = 0 := by
    have hy : y ∈ (H(s)).toSubmodule ⊔ (LieAlgebra.ad K L s).range :=
      hcompl.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, ← adjointCentralizerTraceForm_apply s x ⟨u, hu⟩, hx, zero_add]
    change killingForm K L (x : L) ⁅s, v⁆ = 0
    rw [← LieModule.traceForm_apply_lie_apply, ← lie_skew, (mem_adjointCentralizer_iff s _).mp x.2,
      neg_zero, map_zero, LinearMap.zero_apply]
  apply (centerQuotientLieHom_eq_zero_iff (x : L)).mp
  apply (LieAlgebra.IsKilling.killingForm_nondegenerate K (L ⧸ Z)).1
  intro y
  obtain ⟨u, rfl⟩ := centerQuotientLieHom_surjective y
  rw [killingForm_centerQuotient]
  exact hzero u

/-- In a finite-dimensional Lie algebra with nondegenerate Killing form on its
central quotient, the centralizer of an element with semisimple adjoint
action has central solvable radical. -/
theorem hasCentralRadical_adjointCentralizer {s : L}
    (hs : (LieAlgebra.ad K L s).IsSemisimple) : HasCentralRadical K (H(s)) := by
  apply hasCentralRadical_of_radical_le
  intro x hx
  apply (LieModule.mem_maxTrivSubmodule K (H(s)) (H(s)) x).mpr
  intro y
  apply Subtype.ext
  have hz : ((⁅y, x⁆ : H(s)) : L) ∈ Z :=
    mem_center_of_adjointCentralizerTraceForm_eq_zero hs ⁅y, x⁆ fun z ↦
      traceForm_eq_zero_of_mem_lie_radical
        (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) hx) z
  have hd : ((⁅y, x⁆ : H(s)) : L) ∈ D := by
    change ⁅(y : L), (x : L)⁆ ∈ (D : LieSubalgebra K L).toSubmodule
    rw [coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨(y : L), (x : L), rfl⟩
  exact (Submodule.disjoint_def.mp
    (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint) _ hz hd

/-- The central quotient of the semisimple adjoint centralizer has
nondegenerate Killing form. -/
theorem isKilling_adjointCentralizer_centerQuotient {s : L}
    (hs : (LieAlgebra.ad K L s).IsSemisimple) :
    LieAlgebra.IsKilling K (H(s) ⧸ LieAlgebra.center K (H(s))) :=
  isKilling_centerQuotient ((hasCentralRadical_iff K (H(s))).mp
    (hasCentralRadical_adjointCentralizer hs))

end Centralizer

end Langlands.Algebra

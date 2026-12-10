import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanSubgroupNormalizer
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-! # The Lie algebra of the zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

open private commute_of_forall_commute_exp from
  Langlands.Representation.RealReductive.CartanSubgroupNormalizer
open private regularTrace_dagger from
  Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem mem_zeroLeviSubgroup_leviExp_iff (X : P.leviLie) :
    (P.leviExp X : G) ∈ P.zeroLeviSubgroup ↔
      ∀ (χ : P.leviSubgroup →* ℝˣ), Continuous χ → P.charLog χ X = 0 := by
  have hzero : (P.leviExp X : G) ∈ P.zeroLeviSubgroup ↔
      P.leviExp X ∈ P.leviGroup.zeroGroup := by
    constructor
    · rintro ⟨h, hχ⟩
      exact hχ
    · exact fun h => ⟨(P.leviExp X).2, h⟩
  rw [hzero, P.leviGroup.mem_zeroGroup_iff_abs]
  refine forall_congr' fun χ => imp_congr_right fun _ => ?_
  exact ⟨fun h => by simp [ParabolicPair.charLog, h],
    Real.eq_one_of_pos_of_log_eq_zero (abs_pos.mpr (χ _).ne_zero)⟩

private theorem traceForm_dagger_eq_of_mem_splitPart (X : 𝔸)
    {H : 𝔸} (hH : H ∈ P.splitPart) :
    traceForm (R.dagger X) H = traceForm X H := by
  have h := regularTrace_dagger R (R.dagger X * H)
  rw [R.dagger.apply_mul, R.dagger.apply_apply, P.dagger_eq H hH] at h
  change traceForm H X = traceForm (R.dagger X) H at h
  rw [traceForm_comm H X] at h
  exact h.symm

private theorem involutionTraceForm_eq_two_traceForm_of_mem_splitPart (X : 𝔸)
    {H : 𝔸} (hH : H ∈ P.splitPart) :
    involutionTraceForm R.dagger X H = 2 * traceForm X H := by
  rw [involutionTraceForm_apply, P.dagger_eq H hH]
  change traceForm (R.dagger X) H + traceForm H X = _
  rw [traceForm_dagger_eq_of_mem_splitPart P _ hH, traceForm_comm H X, two_mul]

private theorem charLog_eq_zero_of_trace_orthogonal {X : P.leviLie}
    (hX : ∀ H ∈ P.splitPart, traceForm (X : 𝔸) H = 0)
    {χ : P.leviSubgroup →* ℝˣ} (hχ : Continuous χ) : P.charLog χ X = 0 := by
  let dX : P.leviLie := ⟨R.dagger (X : 𝔸), P.dagger_mem_leviLie X.2⟩
  let Y : P.leviLie := (2 : ℝ)⁻¹ • (X + dX)
  let Z : P.leviLie := (2 : ℝ)⁻¹ • (X - dX)
  have hσY : R.dagger (Y : 𝔸) = Y := by
    change R.dagger ((2 : ℝ)⁻¹ • ((X : 𝔸) + R.dagger (X : 𝔸))) = Y
    simp only [R.dagger.apply_smul, R.dagger.apply_add, R.dagger.apply_apply]
    exact congrArg ((2 : ℝ)⁻¹ • ·) (add_comm _ _)
  have hσZ : R.dagger (Z : 𝔸) = -(Z : 𝔸) := by
    change R.dagger ((2 : ℝ)⁻¹ • ((X : 𝔸) - R.dagger (X : 𝔸))) = -(Z : 𝔸)
    simp only [R.dagger.apply_smul, map_sub, R.dagger.apply_apply]
    change (2 : ℝ)⁻¹ • (R.dagger (X : 𝔸) - X) = -((2 : ℝ)⁻¹ • ((X : 𝔸) - R.dagger (X : 𝔸)))
    rw [← smul_neg, neg_sub]
  have hY : (Y : 𝔸) ∈ P.leviBracket := by
    refine P.mem_leviBracket_of_orthogonal Y.2 hσY fun H hH => ?_
    rw [involutionTraceForm_eq_two_traceForm_of_mem_splitPart P _ hH]
    change 2 * traceForm ((2 : ℝ)⁻¹ • ((X : 𝔸) + R.dagger (X : 𝔸))) H = 0
    rw [traceForm_smul_left, traceForm_add_left, traceForm_dagger_eq_of_mem_splitPart P _ hH,
      hX _ hH, add_zero, mul_zero, mul_zero]
  have hZ : (P.leviExp Z : G) ∈ R.maximalCompact := by
    rw [R.mem_maximalCompact_iff_dagger_mul_self, P.toUnits_leviExp, coe_expUnit,
      involution_apply_exp, hσZ, ← exp_add_of_commute' (Commute.refl (Z : 𝔸)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  have hZ' : (P.leviExp Z : G) ∈ P.zeroLeviSubgroup :=
    ⟨(P.leviExp Z).2, fun ψ hψ => P.sq_eq_one_of_mem_maximalCompact ψ hψ _ hZ⟩
  have hSum : X = Y + Z := by
    dsimp [Y, Z]
    module
  rw [hSum, P.charLog_add hχ, P.charLog_eq_zero_of_mem_leviBracket hχ hY Y.2,
    (mem_zeroLeviSubgroup_leviExp_iff P Z).mp hZ' χ hχ, zero_add]

/-- The Lie algebra of `M` consists of the vectors centralizing the split
component and trace-orthogonal to it. -/
theorem zeroLeviLieAlgebraStatement : ZeroLeviLieAlgebraStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P X
  constructor
  · intro hm
    have hexp := P.zeroLevi.mem_lieAlgebra.mp hm
    have hX : X ∈ R.lieAlgebra := R.mem_lieAlgebra.mpr fun t => by
      obtain ⟨z, hz⟩ := hexp t
      exact ⟨z, hz⟩
    have hcomm (H : 𝔸) (hH : H ∈ P.splitPart) : Commute X H := by
      apply commute_of_forall_commute_exp
      intro t
      obtain ⟨z, hz⟩ := hexp t
      have h := (P.toUnits_mem_leviUnits_iff.mpr z.2.1).2 H hH
      change ((R.toUnits (z : G) : 𝔸ˣ) : 𝔸) = NormedSpace.exp (t • X) at hz
      rwa [← hz]
    let V : P.leviLie := ⟨X, hX, hcomm⟩
    let H : P.leviLie := ⟨P.splitProj X, P.splitPart_le_leviLie (P.splitProj_mem X)⟩
    obtain ⟨z, hz⟩ := hexp 1
    have hVz : (P.leviExp V : G) = (z : G) := by
      apply R.toUnits_injective
      apply Units.ext
      rw [← P.zeroLevi_toUnits_apply, hz, one_smul, P.toUnits_leviExp, coe_expUnit]
    have hV : (P.leviExp V : G) ∈ P.zeroLeviSubgroup := hVz.symm ▸ z.2
    have hO (K : 𝔸) (hK : K ∈ P.splitPart) :
        traceForm ((V - H : P.leviLie) : 𝔸) K = 0 := by
      have h := P.involutionTraceForm_sub_splitProj X hK
      rw [involutionTraceForm_eq_two_traceForm_of_mem_splitPart P _ hK] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hH : (P.leviExp H : G) ∈ P.zeroLeviSubgroup := by
      apply (mem_zeroLeviSubgroup_leviExp_iff P H).mpr
      intro χ hχ
      have hz := charLog_eq_zero_of_trace_orthogonal P hO hχ
      rw [show V - H = V + (-H) by rw [sub_eq_add_neg], P.charLog_add hχ,
        show P.charLog χ (-H) = -P.charLog χ H from (P.charLogLinear hχ).map_neg H,
        (mem_zeroLeviSubgroup_leviExp_iff P V).mp hV χ hχ, zero_add,
        neg_eq_zero] at hz
      exact hz
    have hProj : P.splitProj X = 0 :=
      P.eq_zero_of_leviExp_mem_zeroLeviSubgroup (P.splitProj_mem X) hH
    refine ⟨hX, fun K hK => ⟨(hcomm K hK).eq, ?_⟩⟩
    have h := hO K hK
    change traceForm (X - P.splitProj X) K = 0 at h
    rwa [hProj, sub_zero] at h
  · rintro ⟨hX, hM⟩
    let V : P.leviLie := ⟨X, hX, fun H hH => (hM H hH).1⟩
    apply P.zeroLevi.mem_lieAlgebra.mpr
    intro t
    have hm : (P.leviExp (t • V) : G) ∈ P.zeroLeviSubgroup := by
      apply (mem_zeroLeviSubgroup_leviExp_iff P (t • V)).mpr
      intro χ hχ
      rw [P.charLog_smul hχ, charLog_eq_zero_of_trace_orthogonal P (fun H hH => (hM H hH).2) hχ,
        mul_zero]
    refine ⟨⟨(P.leviExp (t • V) : G), hm⟩, ?_⟩
    rw [P.zeroLevi_toUnits_apply, P.toUnits_leviExp, coe_expUnit]
    rfl

end Langlands.RealReductive

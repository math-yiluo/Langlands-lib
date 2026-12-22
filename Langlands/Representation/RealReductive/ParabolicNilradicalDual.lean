import Langlands.Representation.RealReductive.RegularTraceContraction
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! # Trace duals in opposite nilradicals and the bracket correction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Module
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

local notation "B" => R.lieAlgebraTraceForm
local notation "𝔤" => R.lieAlgebra

/-- The positive nilradical, included in the ambient Lie algebra. -/
def nilTraceMap : P.nilradical →ₗ[ℝ] R.lieAlgebra :=
  Submodule.inclusion (iSup₂_le fun _ _ _ h => (P.mem_rootSpace.mp h).1)

/-- The negative nilradical parametrized by the positive one via the involution. -/
def oppTraceMap : P.nilradical →ₗ[ℝ] R.lieAlgebra := R.daggerLie.comp P.nilTraceMap

local notation "n₊" => P.nilTraceMap
local notation "n₋" => P.oppTraceMap

private def nilTracePairing : LinearMap.BilinForm ℝ P.nilradical :=
  (B).compl₁₂ n₋ n₊

private theorem nilTracePairing_nondegenerate : P.nilTracePairing.Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  by_contra hn
  have h : n₊ X ≠ 0 := fun he => hn (Subtype.ext (congrArg (fun Z : 𝔤 => (Z : 𝔸)) he))
  have hp := R.lieAlgebraTraceForm_daggerLie_pos h
  rw [R.lieAlgebraTraceForm_comm] at hp
  exact hp.ne' (hX X)

abbrev nilTraceBasis := Module.finBasis ℝ P.nilradical

private def nilTraceDual (i : Fin (Module.finrank ℝ P.nilradical)) : P.nilradical :=
  (P.nilTracePairing.toDual P.nilTracePairing_nondegenerate).symm (P.nilTraceBasis.coord i)

/-- The positive vectors in the paired part of the trace contraction. -/
def nilCasimirVector (i : Fin (Module.finrank ℝ P.nilradical)) : 𝔤 := n₊ (P.nilTraceBasis i)

/-- Their trace-dual vectors in the opposite nilradical. -/
def oppCasimirVector (i : Fin (Module.finrank ℝ P.nilradical)) : 𝔤 := n₋ (P.nilTraceDual i)

local notation "X₊" => P.nilCasimirVector
local notation "X₋" => P.oppCasimirVector

theorem nilCasimirVector_mem (i : Fin (Module.finrank ℝ P.nilradical)) :
    (X₊ i : 𝔸) ∈ P.nilradical := (P.nilTraceBasis i).property

theorem oppCasimirVector_spec (i : Fin (Module.finrank ℝ P.nilradical)) (Z : P.nilradical) :
    B (X₋ i) (n₊ Z) = P.nilTraceBasis.repr Z i := by
  let e := P.nilTracePairing.toDual P.nilTracePairing_nondegenerate
  calc
    _ = e (e.symm (P.nilTraceBasis.coord i)) Z :=
      (LinearMap.BilinForm.toDual_def P.nilTracePairing_nondegenerate).symm
    _ = _ := LinearMap.congr_fun (e.apply_symm_apply _) Z

theorem sum_nilCasimirVector (Z : P.nilradical) :
    ∑ i, B (X₋ i) (n₊ Z) • X₊ i = n₊ Z := by
  simp only [oppCasimirVector_spec, nilCasimirVector, ← map_smul, ← map_sum]
  rw [Module.Basis.sum_repr]

theorem sum_oppCasimirVector (Z : P.nilradical) :
    ∑ i, B (X₊ i) (n₋ Z) • X₋ i = n₋ Z := by
  unfold oppCasimirVector
  simp only [← map_smul, ← map_sum]
  apply congrArg n₋
  apply (P.nilTracePairing.toDual P.nilTracePairing_nondegenerate).injective
  apply LinearMap.ext
  intro W
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, map_sum, LinearMap.sum_apply]
  calc
    _ = B (∑ i, B (X₋ i) (n₊ W) • X₊ i) (n₋ Z) := by
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_comm _ _
    _ = _ := by rw [sum_nilCasimirVector, R.lieAlgebraTraceForm_comm]; rfl

/-- The Lie bracket term arising on moving positive vectors to the left. -/
def nilCasimirBracket : 𝔤 := ∑ i, ⁅X₊ i, X₋ i⁆

private theorem regular_nil (Z : P.nilradical) :
    ∃ W : P.nilradical, ⁅P.regularLie, n₊ Z⁆ = n₊ W :=
  ⟨⟨_, P.lie_mem_nilradical P.regular_mem Z.property⟩, Subtype.ext rfl⟩

private theorem regular_opp (Z : P.nilradical) :
    ∃ W : P.nilradical, ⁅P.regularLie, n₋ Z⁆ = n₋ W := by
  obtain ⟨W, hW⟩ := P.regular_nil Z
  refine ⟨-W, ?_⟩
  have h : R.daggerLie P.regularLie = P.regularLie := Subtype.ext P.dagger_regular
  change ⁅P.regularLie, R.daggerLie (n₊ Z)⁆ = R.daggerLie (n₊ (-W))
  rw [map_neg, ← hW, map_neg, R.daggerLie_lie, h, lie_skew]

theorem regular_lie_nilCasimirBracket : ⁅P.regularLie, P.nilCasimirBracket⁆ = 0 := by
  have hp (i : Fin (Module.finrank ℝ P.nilradical)) :
      ⁅P.regularLie, X₊ i⁆ = ∑ k, B (X₋ k) ⁅P.regularLie, X₊ i⁆ • X₊ k := by
    obtain ⟨Z, hz⟩ := P.regular_nil (P.nilTraceBasis i)
    rw [nilCasimirVector, hz, sum_nilCasimirVector]
  have hm (i : Fin (Module.finrank ℝ P.nilradical)) :
      ⁅P.regularLie, X₋ i⁆ = ∑ k, B (X₊ k) ⁅P.regularLie, X₋ i⁆ • X₋ k := by
    obtain ⟨Z, hz⟩ := P.regular_opp (P.nilTraceDual i)
    rw [oppCasimirVector, hz, sum_oppCasimirVector]
  unfold nilCasimirBracket
  rw [lie_sum]
  simp only [leibniz_lie P.regularLie (X₊ _) (X₋ _), Finset.sum_add_distrib]
  apply eq_neg_iff_add_eq_zero.mp
  calc
    _ = ∑ i, ∑ k, B (X₋ k) ⁅P.regularLie, X₊ i⁆ • ⁅X₊ k, X₋ i⁆ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv => lhs; arg 1; rw [hp i]
      rw [sum_lie]
      simp only [smul_lie]
    _ = _ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv => rhs; arg 1; arg 2; rw [hm k]
      rw [lie_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lie_smul, ← neg_smul, ← R.lieAlgebraTraceForm_lie_left,
        R.lieAlgebraTraceForm_comm]

theorem nilCasimirBracket_mem_leviLie : (P.nilCasimirBracket : 𝔸) ∈ P.leviLie := by
  have h : P.regular * (P.nilCasimirBracket : 𝔸) = (P.nilCasimirBracket : 𝔸) * P.regular :=
    sub_eq_zero.mp (congrArg Subtype.val P.regular_lie_nilCasimirBracket)
  exact P.mem_leviLie.mpr ⟨P.nilCasimirBracket.property,
    fun _ hH => (P.regular_spec _ P.nilCasimirBracket.property h _ hH).symm⟩

theorem nilCasimirBracket_pair (L : P.leviLieSubalgebra) :
    B P.nilCasimirBracket (P.leviInclusion L) = 2 * P.rho (P.leviSplitProjection L) := by
  rw [← P.leviNilradicalTrace_eq, nilCasimirBracket, map_sum, LinearMap.sum_apply]
  conv =>
    rhs
    dsimp only [leviNilradicalTrace, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.trace_eq_matrix_trace ℝ P.nilTraceBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, ← P.oppCasimirVector_spec,
    R.lieAlgebraTraceForm_lie_left, ← map_neg, lie_skew]
  rfl

end Langlands.RealReductive.ParabolicPair

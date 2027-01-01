import Langlands.Representation.RealReductive.CayleyCorootCoverage

/-! # Strong orthogonality from even real Cartan pairings -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanPositiveSystemExists
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α β : h →ₗ[ℝ] ℂ}
set_option maxHeartbeats 1800000

namespace RealCartanRootTriple
variable (C : R.RealCartanRootTriple h α) (D : R.RealCartanRootTriple h β)

/-- Normalizing factor between root evaluation and pairing with the real coroot. -/
def corootScale : ℝ := R.lieAlgebraTraceForm C.positive (R.daggerLie C.positive)

theorem corootScale_pos : 0 < C.corootScale := by
  apply R.lieAlgebraTraceForm_daggerLie_pos
  intro he
  have hc := C.bracket
  rw [he,zero_lie] at hc
  exact C.isSl2Triple.h_ne_zero hc.symm

theorem trace_coroot_apply (Z : h) :
    R.lieAlgebraTraceForm C.coroot Z = (α Z).re * C.corootScale := by
  rw [← C.bracket,R.lieAlgebraTraceForm_lie_left,← lie_skew C.positive (Z : R.lieAlgebra),
    C.positive_bracket,map_neg,neg_neg,map_smul,smul_eq_mul,
    R.lieAlgebraTraceForm_symmetric (R.daggerLie C.positive) C.positive]
  rfl

theorem corootScale_pairing : (α D.coroot).re * C.corootScale = (β C.coroot).re * D.corootScale := by
  rw [← C.trace_coroot_apply,← D.trace_coroot_apply,R.lieAlgebraTraceForm_symmetric]

/-- Positive mutual Cartan integers at least two force equality of real roots. -/
theorem eq_of_pairings_ge_two (ha : R.IsRealCartanRoot h α) (hb : R.IsRealCartanRoot h β)
    (hab : 2 ≤ (α D.coroot).re) (hba : 2 ≤ (β C.coroot).re) : α = β := by
  have he : C.coroot = D.coroot := by
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hne
    have hpos := R.lieAlgebraTraceForm_daggerLie_pos hne
    rw [map_sub,map_sub R.daggerLie,C.daggerLie_coroot,D.daggerLie_coroot,LinearMap.sub_apply] at hpos
    change 0 < R.lieAlgebraTraceForm C.coroot ((C.coroot - D.coroot : h) : R.lieAlgebra) -
      R.lieAlgebraTraceForm D.coroot ((C.coroot - D.coroot : h) : R.lieAlgebra) at hpos
    rw [C.trace_coroot_apply,D.trace_coroot_apply,map_sub,map_sub,Complex.sub_re,Complex.sub_re,
      C.coroot_value,D.coroot_value] at hpos
    exact hpos.not_ge (sub_nonpos.mpr (le_trans
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) C.corootScale_pos.le)
      (mul_nonneg (sub_nonneg.mpr hba) D.corootScale_pos.le)))
  have hs := C.corootScale_pairing D
  rw [← he,C.coroot_value,he,D.coroot_value] at hs
  have hscale : C.corootScale = D.corootScale := by linarith
  apply LinearMap.ext
  intro Z
  refine Complex.ext ?_ ((ha.2 Z).trans (hb.2 Z).symm)
  apply mul_right_cancel₀ D.corootScale_pos.ne'
  rw [← D.trace_coroot_apply,← hscale,← C.trace_coroot_apply,he]
end RealCartanRootTriple

/-- All Cartan roots vanishing on `U` are real and each takes even values
on the coroots of all the others, expressed by absence from the negative counts. -/
def HasEvenRealPairingsOn (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}
    (U : Set h) : Prop :=
  ∀ α, R.IsCartanRoot h α → (∀ Z ∈ U, α Z = 0) → R.IsRealCartanRoot h α ∧
    ∀ C : R.RealCartanRootTriple h α, ∀ β ∈ C.negativeCorootRoots, ¬ ∀ Z ∈ U, β Z = 0

namespace HasEvenRealPairingsOn
variable {U : Set h} (hu : R.HasEvenRealPairingsOn U)
include hu

theorem ge_two (ha : R.IsCartanRoot h α) (hb : R.IsCartanRoot h β)
    (hα : ∀ Z ∈ U, α Z = 0) (hβ : ∀ Z ∈ U, β Z = 0)
    (D : R.RealCartanRootTriple h β) (hp : 0 < (α D.coroot).re) : 2 ≤ (α D.coroot).re := by
  obtain ⟨m,hm⟩ := D.exists_even_coroot_of_not_mem ha (fun h => (hu β hb hβ).2 D α h hα)
  have he : (α D.coroot).re = 2 * (m : ℝ) := by rw [hm]; simp
  rw [he] at hp ⊢
  have hm' : 0 < (m : ℝ) := by linarith
  have h1 := Int.add_one_le_of_lt (show (0 : ℤ) < m by exact_mod_cast hm')
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast h1
  linarith

theorem eq_of_pos (hh : R.IsThetaStableCartan h) (ha : R.IsCartanRoot h α) (hb : R.IsCartanRoot h β)
    (hα : ∀ Z ∈ U, α Z = 0) (hβ : ∀ Z ∈ U, β Z = 0)
    (D : R.RealCartanRootTriple h β) (hp : 0 < (α D.coroot).re) : α = β := by
  obtain ⟨C⟩ := R.nonempty_realCartanRootTriple hh (hu α ha hα).1
  have hpos := mul_pos hp C.corootScale_pos
  rw [C.corootScale_pairing D] at hpos
  exact C.eq_of_pairings_ge_two D (hu α ha hα).1 (hu β hb hβ).1 (hu.ge_two ha hb hα hβ D hp)
    (hu.ge_two hb ha hβ hα C (pos_of_mul_pos_left hpos D.corootScale_pos.le))

theorem orthogonal (hh : R.IsThetaStableCartan h) (ha : R.IsCartanRoot h α) (hb : R.IsCartanRoot h β)
    (hα : ∀ Z ∈ U, α Z = 0) (hβ : ∀ Z ∈ U, β Z = 0)
    (hne : α ≠ β) (hop : α ≠ -β) (D : R.RealCartanRootTriple h β) : α D.coroot = 0 := by
  refine Complex.ext ?_ ((hu α ha hα).1.2 _)
  rcases lt_trichotomy (α D.coroot).re 0 with hn|he|hp
  · have h := hu.eq_of_pos hh (isCartanRoot_neg hh ha) hb
      (fun Z hz => by simp [hα Z hz]) hβ D (by simpa using hn)
    exact (hop (by simpa using congrArg Neg.neg h)).elim
  · exact he
  · exact (hne (hu.eq_of_pos hh ha hb hα hβ D hp)).elim

theorem stronglyOrthogonal (hh : R.IsThetaStableCartan h) (ha : R.IsCartanRoot h α)
    (hb : R.IsCartanRoot h β) (hα : ∀ Z ∈ U, α Z = 0) (hβ : ∀ Z ∈ U, β Z = 0)
    (hne : α ≠ β) (hop : α ≠ -β) : R.AreStronglyOrthogonalCartanRoots h α β := by
  obtain ⟨D⟩ := R.nonempty_realCartanRootTriple hh (hu β hb hβ).1
  have hz := hu.orthogonal hh ha hb hα hβ hne hop D
  refine ⟨fun e => hop (eq_neg_of_add_eq_zero_left e), sub_ne_zero.mpr hne, ?_, ?_⟩
  · intro he
    have h := hu.eq_of_pos hh he hb (fun Z hZ => by simp [hα Z hZ,hβ Z hZ]) hβ D
      (by rw [LinearMap.add_apply,hz,zero_add,D.coroot_value]; norm_num)
    exact ha.1 (add_eq_right.mp h)
  · intro he
    have h := hu.eq_of_pos hh (isCartanRoot_neg hh he) hb
      (fun Z hZ => by simp [hα Z hZ,hβ Z hZ]) hβ D
      (by rw [LinearMap.neg_apply,LinearMap.sub_apply,hz,zero_sub,neg_neg,D.coroot_value]; norm_num)
    rw [neg_sub] at h
    exact ha.1 (sub_eq_self.mp h)

end HasEvenRealPairingsOn
end Langlands.RealReductive.RealReductiveGroup

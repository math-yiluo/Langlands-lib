import Langlands.Representation.RealReductive.CartanDimension
import Langlands.Representation.RealReductive.CartanOrbitMinimum

/-! # A Cartan criterion for abelian subalgebras -/

noncomputable section

set_option autoImplicit false

open LieAlgebra LieSubalgebra Module

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The Lie algebra centralizer of a Lie subalgebra. -/
def lieSubalgebraCentralizer (h : LieSubalgebra ℝ R.lieAlgebra) : LieSubalgebra ℝ R.lieAlgebra where
  carrier := {Y | ∀ X ∈ h, ⁅X, Y⁆ = 0}
  zero_mem' := fun X _ => lie_zero X
  add_mem' {Y Z} hY hZ := fun X hX => by
    change ⁅X, Y + Z⁆ = 0
    rw [lie_add, hY X hX, hZ X hX, add_zero]
  smul_mem' r Y hY := fun X hX => by
    change ⁅X, r • Y⁆ = 0
    rw [lie_smul, hY X hX, smul_zero]
  lie_mem' {Y Z} hY hZ := fun X hX => by
    rw [leibniz_lie, hY X hX, hZ X hX, zero_lie, lie_zero, add_zero]

theorem mem_lieSubalgebraCentralizer {h : LieSubalgebra ℝ R.lieAlgebra} {Y : R.lieAlgebra} :
    Y ∈ R.lieSubalgebraCentralizer h ↔ ∀ X ∈ h, ⁅X, Y⁆ = 0 := Iff.rfl

/-- An abelian subalgebra with no nontrivial generalized adjoint zero vectors
in degree two lies in a Cartan subalgebra. -/
theorem exists_cartan_of_abelian_of_lie_lie_eq_zero
    {h : LieSubalgebra ℝ R.lieAlgebra}
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, ⁅X, Y⁆ = 0)
    (hker : ∀ X ∈ h, ∀ Y : R.lieAlgebra, ⁅X, ⁅X, Y⁆⁆ = 0 → ⁅X, Y⁆ = 0) :
    ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra t ∧ h ≤ t := by
  let C := R.lieSubalgebraCentralizer h
  obtain ⟨U, hU⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := C)
  let b := engel ℝ U
  let t := b.map C.incl
  have hb : b.IsCartanSubalgebra := hU
  have htC : t ≤ C := fun _ ⟨Y, _, he⟩ => he ▸ Y.property
  have ht : h ≤ t := by
    intro X hX
    have hXc : X ∈ C := R.mem_lieSubalgebraCentralizer.mpr fun Y hY => hcomm Y hY X hX
    refine ⟨⟨X, hXc⟩, ?_, rfl⟩
    rw [← hb.self_normalizing]
    apply (b.mem_normalizer_iff' _).mpr
    intro Y _
    have hY := R.mem_lieSubalgebraCentralizer.mp Y.property X hX
    have he : ⁅Y, (⟨X, hXc⟩ : C)⁆ = 0 := by
      apply Subtype.ext
      change ⁅(Y : R.lieAlgebra), X⁆ = 0
      rw [← lie_skew, hY, neg_zero]
    rw [he]
    exact b.zero_mem
  refine ⟨t, ⟨?_, ?_⟩, ht⟩
  · exact (b.equivMapOfInjective C.incl Subtype.val_injective).nilpotent_iff_equiv_nilpotent.mp
      hb.nilpotent
  · apply le_antisymm ?_ t.le_normalizer
    intro Y hY
    have hYC : Y ∈ C := by
      apply R.mem_lieSubalgebraCentralizer.mpr
      intro X hX
      apply hker X hX Y
      exact R.mem_lieSubalgebraCentralizer.mp (htC ((t.mem_normalizer_iff' Y).mp hY X (ht hX)))
        X hX
    let Yc : C := ⟨Y, hYC⟩
    have hYb : Yc ∈ b.normalizer := by
      apply (b.mem_normalizer_iff' Yc).mpr
      intro X hX
      obtain ⟨Z, hZ, he⟩ := (t.mem_normalizer_iff' Y).mp hY (X : R.lieAlgebra) ⟨X, hX, rfl⟩
      have hEq : Z = ⁅X, Yc⁆ := Subtype.ext he
      exact hEq ▸ hZ
    exact ⟨Yc, hb.self_normalizing ▸ hYb, rfl⟩

/-- An abelian subalgebra of rank dimension with no nontrivial generalized
adjoint zero vectors in degree two is Cartan. -/
theorem isCartanSubalgebra_of_finrank_eq_rank_of_lie_lie_eq_zero
    {h : LieSubalgebra ℝ R.lieAlgebra}
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, ⁅X, Y⁆ = 0)
    (hker : ∀ X ∈ h, ∀ Y : R.lieAlgebra, ⁅X, ⁅X, Y⁆⁆ = 0 → ⁅X, Y⁆ = 0)
    (hr : finrank ℝ h = LieAlgebra.rank ℝ R.lieAlgebra) :
    R.IsCartanSubalgebra h := by
  obtain ⟨t, ht, hht⟩ := R.exists_cartan_of_abelian_of_lie_lie_eq_zero hcomm hker
  have he : h = t := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le
    hht ((R.finrank_cartan_eq_rank ht).trans hr.symm).le)
  exact he.symm ▸ ht

/-- An abelian subalgebra stable under the involution is contained in a Cartan subalgebra. -/
theorem exists_cartan_of_abelian_of_dagger_stable
    {h : LieSubalgebra ℝ R.lieAlgebra}
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, ⁅X, Y⁆ = 0)
    (hdagger : ∀ X ∈ h, R.daggerLie X ∈ h) :
    ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra t ∧ h ≤ t := by
  apply R.exists_cartan_of_abelian_of_lie_lie_eq_zero hcomm
  intro X hX Y hXY
  have hnorm := hcomm X hX (R.daggerLie X) (hdagger X hX)
  have hZ := R.lie_daggerLie_eq_zero_of_commutes_daggerLie hnorm hXY
  have hd : ⁅R.daggerLie X, ⁅X, Y⁆⁆ = 0 := by
    have hcoe := congrArg (fun U : R.lieAlgebra => (U : A)) hZ
    have he : (X : A) * R.dagger ((⁅X, Y⁆ : R.lieAlgebra) : A) =
        R.dagger ((⁅X, Y⁆ : R.lieAlgebra) : A) * (X : A) := sub_eq_zero.mp hcoe
    have hf := congrArg (fun a : A => R.dagger a) he.symm
    apply Subtype.ext
    apply sub_eq_zero.mpr
    simpa only [R.coe_daggerLie, R.dagger.apply_mul, R.dagger.apply_apply] using hf
  have hform : involutionTraceForm R.dagger ((⁅X, Y⁆ : R.lieAlgebra) : A)
      ((⁅X, Y⁆ : R.lieAlgebra) : A) =
      involutionTraceForm R.dagger (Y : A) (⁅R.daggerLie X, ⁅X, Y⁆⁆ : R.lieAlgebra) := by
    change involutionTraceForm R.dagger ((X : A) * Y - (Y : A) * X)
      ((⁅X, Y⁆ : R.lieAlgebra) : A) =
      involutionTraceForm R.dagger Y (R.dagger (X : A) * ((⁅X, Y⁆ : R.lieAlgebra) : A) -
        ((⁅X, Y⁆ : R.lieAlgebra) : A) * R.dagger X)
    simp only [map_sub, LinearMap.sub_apply]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]
  rw [hd, ZeroMemClass.coe_zero, map_zero] at hform
  by_contra hn
  exact (involutionTraceForm_self_pos R.dagger_isPositive
    (fun he => hn (Subtype.ext he))).ne' hform

/-- An abelian involution-stable subalgebra of rank dimension is Cartan. -/
theorem isCartanSubalgebra_of_finrank_eq_rank_of_dagger_stable
    {h : LieSubalgebra ℝ R.lieAlgebra}
    (hcomm : ∀ X ∈ h, ∀ Y ∈ h, ⁅X, Y⁆ = 0)
    (hdagger : ∀ X ∈ h, R.daggerLie X ∈ h)
    (hr : finrank ℝ h = LieAlgebra.rank ℝ R.lieAlgebra) :
    R.IsCartanSubalgebra h := by
  obtain ⟨t, ht, hht⟩ := R.exists_cartan_of_abelian_of_dagger_stable hcomm hdagger
  have he : h = t := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le
    hht ((R.finrank_cartan_eq_rank ht).trans hr.symm).le)
  exact he.symm ▸ ht

end Langlands.RealReductive.RealReductiveGroup

import Langlands.Endoscopy.LieGlobal.OrdinaryReduction

/-! # Passing between the ordinary kernel sums and relative factors -/

namespace Langlands.Endoscopy.LieGlobal

open _root_.AlgebraicGeometry GroupScheme Weighted.RationalLie
open LieKernel LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj Weighted.RationalLie LieKernel.Instances

universe u

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {D : OrdinaryData G H} {y : Space H} {z : Space G}

/-- The reverse fibre is presented first, then each of its stable classes. -/
theorem ordinaryReps_nonempty (h : OrdinaryFinite K D) (hy : y ∈ D.rows) (hz : Regular G z) :
    Nonempty (OrdinaryReps K D y z) := by
  obtain ⟨⟨X⟩, ⟨Y⟩⟩ := h.1 y hy
  obtain ⟨⟨Z⟩, hc⟩ := h.2 z hz
  exact ⟨⟨X, Y, Z, fun k => Classical.choice (hc (Z.point k) (Z.reps.mem k))⟩⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {Q : Kernel H ψ}

/-- The two expressions acquire the same denominator, also for empty sums. -/
theorem ordinaryRatioAt_iff {y₀ : Space H} {x₀ : Space G}
    (href : D.image y₀ x₀) (R : OrdinaryReps K D y z) :
    OrdinaryRatioAt P Q y₀ x₀ R ↔ OrdinaryAt P Q R := by
  have hne := (D.support y₀ x₀).mpr href
  simp only [OrdinaryRatioAt, OrdinaryAt, div_mul_eq_mul_div, ← mul_div_assoc,
    ← Finset.sum_div, div_left_inj' hne]

variable [CharZero F] [IsAlgClosure F K]

theorem ordinaryOfNoImage (h : OrdinaryFinite K D) (hempty : ¬ ∃ y x, D.image y x) :
    OrdinaryComparison K D P Q := by
  have hzero : ∀ y x, D.Δ y x = 0 := fun y x =>
    not_ne_iff.mp fun hne => hempty ⟨y, x, (D.support y x).mp hne⟩
  intro y hy z hz
  refine ⟨ordinaryReps_nonempty h hy hz, fun R => ?_⟩
  simp [OrdinaryAt, hzero]

/-- In the consistent case one reference pair suffices for every row and column. -/
theorem ordinaryOfOneReference (h : OrdinaryFinite K D) {y₀ : Space H} {x₀ : Space G}
    (href : D.image y₀ x₀)
    (hrel : ∀ y ∈ D.rows, ∀ z, Regular G z →
      ∀ R : OrdinaryReps K D y z, OrdinaryRatioAt P Q y₀ x₀ R) :
    OrdinaryComparison K D P Q := by
  intro y hy z hz
  exact ⟨ordinaryReps_nonempty h hy hz,
    fun R => (ordinaryRatioAt_iff href R).mp (hrel y hy z hz R)⟩

end

theorem ordinaryReduction : OrdinaryReductionStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ G H _ _ _ _ D ψ P Q h
  refine ⟨ordinaryOfNoImage h, ?_, ?_⟩
  · intro hcomp y₀ x₀ href y hy z hz R
    exact (ordinaryRatioAt_iff href R).mpr ((hcomp y hy z hz).2 R)
  · intro hrel
    by_cases hc : ∃ y x, D.image y x
    · obtain ⟨y₀, x₀, href⟩ := hc
      exact ordinaryOfOneReference h href (hrel y₀ x₀ href)
    · exact ordinaryOfNoImage h hc

end Langlands.Endoscopy.LieGlobal

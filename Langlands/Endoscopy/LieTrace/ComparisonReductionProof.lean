import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.Nonstandard.TripleClassesProof

/-! # From pointwise comparisons to simultaneous matching -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel Nonstandard
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u

namespace ComparisonReduction

theorem gamma_ne (hw : WeilStatement.{u})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) :
    P.gamma ≠ 0 := by
  have h := (hw G ψ P).2.2.1
  intro h0
  simp [h0] at h

/-- The reverse representatives and their class sizes can be chosen once for each
frequency. This produces a single finite linear combination on the whole row space. -/
theorem ordinary (hc : ColumnTransferStatement.{u,u}) (hw : WeilStatement.{u})
    (hi : BoundedImageStatement.{u}) (hb : OrdinaryBoundsStatement.{u}) :
    OrdinaryImplicationStatement.{u} := by
  classical
  intro F K _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C D ψ P R Q hg hcompat hcomp
  obtain ⟨hp, hr, hq, -⟩ := hcompat
  obtain ⟨hfin, hcut⟩ := hb C D hp.reductive hr.reductive hq.reductive hg
  have hcols : (ordinarySource K D).Compares (ordinaryTarget K D) P Q := by
    intro z hz
    obtain ⟨⟨Z⟩, hclasses⟩ := hfin.2 z hz
    let classes := fun k => Classical.choice (hclasses (Z.point k) (Z.reps.mem k))
    have eq : P.gamma • (ordinarySource K D).column P z =
        Q.gamma • ∑ k, (((classes k).n : ℂ)⁻¹ * D.Δ (Z.point k) z) •
          (ordinaryTarget K D).column Q (Z.point k) := by
      funext r
      have he := (hcomp r.y r.mem z hz).2 ⟨r.X, r.Y, Z, classes⟩
      simp only [OrdinaryAt] at he
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, OrbitalRows.column,
        ordinarySource, ordinaryTarget, one_mul, Finset.mul_sum] at he ⊢
      rw [he, Finset.sum_comm]
    apply (Submodule.smul_mem_iff _ (gamma_ne hw P)).mp
    rw [eq]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro k _
    apply Submodule.smul_mem
    obtain ⟨d⟩ := (hg.2.1 _ _).mp (Z.reps.mem k)
    exact Submodule.subset_span ⟨Z.point k, d.target.Y.regular, rfl⟩
  refine ⟨hp.converges, hq.converges, ?_⟩
  intro f
  obtain ⟨h, hh⟩ := hc P Q _ _ (hi P hp) (hi Q hq) hcols hcut f
  refine ⟨h, ?_⟩
  intro y hy
  refine ⟨(hfin.1 y hy).1, (hfin.1 y hy).2, ?_⟩
  intro X Y
  simpa only [OrbitalRows.values, ordinarySource, ordinaryTarget, one_mul] using!
    congrFun hh ⟨y, hy, X, Y⟩

/-- A correspondence of regular frequencies gives proportional columns. Both
projections are surjective by toral coverage and the stable class bijection. -/
theorem nonstandard (hc : ColumnTransferStatement.{0,0}) (hw : WeilStatement.{0})
    (hi : BoundedImageStatement.{0}) (ht : ToralCoverageStatement)
    (hb : NonstandardBoundsStatement) : NonstandardImplicationStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B T ψ P Q hcompat hcomp
  obtain ⟨hp, hq, hcartan⟩ := hcompat
  obtain ⟨e, he, -⟩ := (tripleClasses T).2.2.2
  have hpair : ∀ z w, T.Corresponds z w → Regular A.group z ∧ Regular B.group w ∧
      P.gamma • (firstRows T).column P z = Q.gamma • (secondRows T).column Q w := by
    intro z w hzw
    obtain ⟨X, hX, hz, hw'⟩ := hzw
    obtain ⟨_, _, _, hz', hwreg, _⟩ := hcartan X hX z hz w hw'
    refine ⟨hz', hwreg, ?_⟩
    funext r
    simpa only [NonstandardAt, Pi.smul_apply, smul_eq_mul, OrbitalRows.column,
      firstRows, secondRows, one_mul] using
      (hcomp r.X r.regular r.first r.second).2.2 r.D r.E z w ⟨X, hX, hz, hw'⟩
  have hforward : (firstRows T).Compares (secondRows T) P Q := by
    intro z hz
    obtain ⟨X, hX, hmem⟩ := ht A hp.reductive z hz
    let C : RegularStableClass A := ⟨_, ⟨z, hmem⟩, X, hX, rfl⟩
    obtain ⟨w, hw'⟩ := (e C).property.1
    obtain ⟨_, hwreg, eq⟩ := hpair z w ((he C (e C) z hmem w hw').mp rfl)
    apply (Submodule.smul_mem_iff _ (gamma_ne hw P)).mp
    rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hwreg, rfl⟩)
  have hback : (secondRows T).Compares (firstRows T) Q P := by
    intro w hw'
    obtain ⟨X, hX, hmem⟩ := ht B hq.reductive w hw'
    let D : RegularStableClass B := ⟨_, ⟨w, hmem⟩, X, hX, rfl⟩
    obtain ⟨z, hz⟩ := (e.symm D).property.1
    obtain ⟨hzreg, _, eq⟩ := hpair z w
      ((he (e.symm D) D z hz w hmem).mp (e.apply_symm_apply D))
    apply (Submodule.smul_mem_iff _ (gamma_ne hw Q)).mp
    rw [← eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, hzreg, rfl⟩)
  have hmatch : ∀ f h, (firstRows T).values P f = (secondRows T).values Q h →
      NormalizedMatches T P Q f h := by
    intro f h heq X hX hA hB
    obtain ⟨hD, hE, -⟩ := hcomp X hX hA hB
    refine ⟨hD, hE, ?_⟩
    intro D E
    simpa only [OrbitalRows.values, firstRows, secondRows, one_mul] using!
      congrFun heq ⟨X, hX, hA, hB, D, E⟩
  refine ⟨hp.converges, hq.converges, ?_, ?_⟩
  · intro f
    obtain ⟨h, hh⟩ := hc P Q _ _ (hi P hp) (hi Q hq) hforward (hb T).1 f
    exact ⟨h, hmatch f h hh⟩
  · intro h
    obtain ⟨f, hf⟩ := hc Q P _ _ (hi Q hq) (hi P hp) hback (hb T).2 h
    exact ⟨f, hmatch f h hf.symm⟩

end ComparisonReduction

theorem comparisonReduction : ComparisonReductionStatement.{u} :=
  ⟨ComparisonReduction.ordinary, ComparisonReduction.nonstandard⟩

end Langlands.Endoscopy.LieTrace

import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalHomogeneityProof
import Mathlib.GroupTheory.OrderOfElement

/-! # Square dilation of subgroup nilpotent orbital distributions -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module QuotientIntegration UnitConjugation

/-- Subgroup nilpotent orbital distributions are homogeneous under square dilation by the
index power of a field unit, with exponent the codimension of the associative centralizer. -/
def LieAlgebraSubgroupNilpotentOrbitalHomogeneityStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ (Γ : Subgroup Aˣ) [Γ.Normal] [Γ.FiniteIndex], IsOpen (Γ : Set Aˣ) →
      ∀ N : A, IsNilpotent N →
        ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer N))]
          [BorelSpace (LeftQuotient (conjugationCentralizer N))]
          (μG : Measure Aˣ) [μG.IsHaarMeasure]
          (μH : Measure (conjugationCentralizer N)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (conjugationCentralizer N))),
          IsCompatible (conjugationCentralizer N) μG μH ν →
          ∀ (hconv : OrbitalIntegralConverges N ν) (t : Fˣ) (f : SchwartzBruhat A),
            subgroupOrbitalDistribution N Γ ν hconv (scalarDilation ((t ^ Γ.index) ^ 2) f) =
              ((distribHaarChar F (t ^ Γ.index) : ℝ) : ℂ) ^
                  (finrank F A - finrank F (Subalgebra.centralizer F {N})) *
                subgroupOrbitalDistribution N Γ ν hconv f

universe u v

theorem lieAlgebraSubgroupNilpotentOrbitalHomogeneity :
    LieAlgebraSubgroupNilpotentOrbitalHomogeneityStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ Γ _ _ hΓ N hN _ _ μG _ μH _ _ ν hν hconv t f
  let _ : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  obtain ⟨u, hu⟩ := nilpotentScalarConjugation (F := F) hN (t ^ 2)
  change conjugationLinearEquiv F u N = (↑(t ^ 2) : F) • N at hu
  have hpow (n : ℕ) :
      conjugationLinearEquiv F (u ^ n) N = (↑((t ^ 2) ^ n) : F) • N := by
    induction n with
    | zero => simp [conjugationLinearEquiv_apply]
    | succ n ih =>
      have hmul :
          conjugationLinearEquiv F (u ^ n * u) N =
            conjugationLinearEquiv F (u ^ n) (conjugationLinearEquiv F u N) := by
        simp [conjugationLinearEquiv_apply, mul_assoc]
      rw [pow_succ u, pow_succ (t ^ 2), hmul, hu, map_smul, ih, smul_smul, Units.val_mul,
        mul_comm]
  have hs : (t ^ 2) ^ Γ.index = (t ^ Γ.index) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  exact subgroupNilpotentOrbitalHomogeneityOfConjugator F N Γ hΓ μG μH ν hν hconv
    (t ^ Γ.index) (u ^ Γ.index) (Γ.pow_index_mem u) (hs ▸ hpow Γ.index) f

end Langlands.HarmonicAnalysis

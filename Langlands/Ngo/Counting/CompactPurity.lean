import Langlands.Ngo.Counting.CompactFrobeniusProof
import Langlands.Cohomology.Weights.Polynomial
import WeilConjectures.ZetaFunction.LissePurity

/-! # Purity for the pullback by model Frobenius -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Counting
open Langlands.Cohomology.Weights

universe u

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

/-- Complex weights of the eigenvalues on the full geometric compact cohomology. -/
def HasCompactWeights (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (j : PadicAlgCl ℓ ≃+* ℂ) : Prop :=
  ∀ (i : ℤ) (c : PadicAlgCl ℓ), (compactFrobenius ℓ X i).HasEigenvalue c →
    HasComplexWeight (Nat.card k) i (j c)

/-- Transport purity of the constant lisse Weil sheaf to model Frobenius.
The scheme may be geometrically disconnected. -/
theorem hasCompactWeights_of_smooth_proper (X : Over (Spec (.of k))) (d : ℕ)
    [IsProper X.hom] [SmoothOfRelativeDimension d X.hom] (j : PadicAlgCl ℓ ≃+* ℂ) :
    HasCompactWeights ℓ k X j := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  have : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  have : SmoothOfRelativeDimension d (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension d X.hom)
  intro i c hc
  let F := WeilSheaf.adicConstant k ℓ X.left
  have hp := WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse d
    (WeilSheaf.isLisse_adicConstant k ℓ X.left)
    (WeilSheaf.isPunctuallyPureOfWeight_adicConstant (ι := j.toRingHom)) i
  rw [zero_add] at hp
  apply hp c
  obtain ⟨e⟩ := WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology
    (WeilSheaf.toComplex.obj F) i
  apply e.hasEigenvalue
  obtain ⟨u, hu⟩ := compactFrobenius_comparison ℓ k X i
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := u v)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,
    fun h => hv.2 (u.map_eq_zero_iff.mp h)⟩
  exact (hu v).symm.trans ((congrArg u hv.apply_eq_smul).trans (map_smul u c v))

end Langlands.Ngo.Counting

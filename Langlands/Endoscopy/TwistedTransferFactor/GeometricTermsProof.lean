import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.TwistedTransferFactor.DualChartProof

/-! # Computing the second factor from lifts of the restricted roots

For every geometric datum with `TransferFactor.Toral.IsTorusCorrespondence`, the proof uses
the dual chart and the realization of the diagram. It needs no evaluation of a character on a
group outside the class of tori.
-/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open TransferFactor hiding rootArgument
open SimultaneousTransfer GeometricDatum

universe u

theorem geometricTerms : GeometricTermsStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ α θ φ N E M X p A C
  have h : A.Realizes M := X.realizes p
  constructor
  · exact Classical.axiomOfChoice fun O => ((h.roots _).mp (A.roots.rep_mem O)).1
  intro i hi t ht v s hs
  let z (O : A.roots.Orbit) := Units.mk0 _ (A.roots.regular _ (A.roots.rep_mem O))
  refine ⟨z, ?_, ?_⟩
  · intro O
    have hm : A.restrict (i O) ∈ A.roots.R := (hi O).symm ▸ A.roots.rep_mem O
    have hn : A.norm t (i O) = A.norm A.t (i O) := by
      unfold Diagram.norm
      rw [rootNorm_eq N.chart ht]
    unfold Diagram.argument
    rw [← C.corootNorm_eq v s hs, ← h.dual_eq _ hm, hn, ← h.norm_eq _ hm, hi O]
    rfl
  · apply Finset.prod_congr rfl
    intro O _
    change (RestrictedRoots.term (D := A.roots) (X.chiDatum p) (A.roots.rep_mem O)).value =
      X.χ p (A.roots.rep O) (z O)
    unfold RootTerm.value RestrictedRoots.term rootCharacter
    apply congrArg (X.χ p (A.roots.rep O))
    apply Units.ext
    exact A.roots.argument_val _ (A.roots.rep_mem O)

end Langlands.Endoscopy.TwistedTransferFactor

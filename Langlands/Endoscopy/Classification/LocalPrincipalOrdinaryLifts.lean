import Langlands.Endoscopy.Classification.LocalPrincipalSignedNorm
import Langlands.Endoscopy.Classification.LocalPrincipalNonsplitNorm
import Langlands.Endoscopy.Classical.SplitBC

/-! # Signed assignments for ordinary classical targets -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme Langlands.GeneralLinear SimultaneousTransfer ClassicalTits
open scoped PointInstances
universe u v

/-- Matrix groups in the split geometric coordinates, using the symmetric
antidiagonal with coefficients one for the even special orthogonal group. -/
def ordinaryMatrices (n : ℕ) (K : Type v) [Field K] :
    (k : Kind) → GeneralLinear (k.dim n) K → Prop
  | .linear, _ => True
  | .symplectic, g => g ∈ SplitBC.points .sp n K
  | .odd, g => g ∈ SplitBC.points .oddSO n K
  | .even, g => PreservesPairing g ∧ g.val.det = 1

/-- In the split geometric representation, the symplectic and odd orthogonal
families admit all signed assignments. In the even orthogonal family the
orientation of the chosen coordinates selects the required parity of flips. -/
def OrdinaryLiftsStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F] {K : Type v} [NormedField K] [CharZero K]
    {H M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [IsAffine M.X.left]
    {Q : LeviCoordinates (Iso.refl H) (Iso.refl M)} {n : ℕ} {k : Kind}
    {B : BlockShape (k.dim n)} (A : Q.WeightMatrices B K Unit)
    (p : rationalPoints (geometricGroup H)) (d : PairedDiagonal k n K)
    (τ : Equiv.Perm (Coord k n)),
    k ≠ .linear → (k ≠ .even → τ = 1) → (∀ i, τ i.rev = (τ i).rev) →
    baseChangeBasePoint (toAlgebraicClosure F) H Q.z ∈ Q.geometricGroupMap.range →
    (∀ g, ordinaryMatrices n K k g → g ∈ (A.rep ()).range) →
    A.value () p = A.rep () p →
    (A.rep () p).val = Matrix.diagonal (fun i => (d.d (τ i) : K)) →
    d.displays A p ∧ ∀ s : Signed n,
      (k = .even → (-1 : ℤˣ) ^ s.flips.card = Equiv.Perm.sign τ) → d.lifts A p s

end Langlands.Endoscopy.Classification.PrincipalCuts

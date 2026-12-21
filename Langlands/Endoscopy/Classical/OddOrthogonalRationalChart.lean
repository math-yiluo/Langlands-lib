import Langlands.Endoscopy.Classification.LocalRationalAubert
import Langlands.GroupScheme.OddOrthogonalMatrix.CharZeroReductive
import Langlands.GroupScheme.OrthogonalMatrix.TypeD
import Langlands.GroupScheme.Torus.MaximalSplitComparison

/-! # The split odd orthogonal rational chart -/

noncomputable section
open AlgebraicGeometry
namespace Langlands.Endoscopy.SplitBC.OddOrthogonal
open GroupScheme OddOrthogonalMatrix Langlands.Endoscopy.Classification

universe u
variable (F : Type u) [Field F] (n : ℕ)

local notation "𝕋" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "D" => OddOrthogonalMatrix.diagonalTorus (Fin n) F

/-- The cocharacter acting with exponents `d` on the left hyperbolic vectors,
`-d` on their partners and zero on the axis. -/
def weights (d : Fin n → ℤ) : cocharacterLattice 𝕋 :=
  (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin n) F).symm d

/-- Each short root evaluates to a signed positive exponent and each long root
to the difference of signed exponents at distinct indices. -/
theorem generic : IsGenericCocharacter D (weights F n (fun i => (n : ℤ) - i.val)) := by
  intro α hα
  rw [GroupScheme.GeneralLinear.latticePairing_coord, weights, LinearEquiv.apply_symm_apply]
  rcases (OddOrthogonalMatrix.mem_roots_iff α).mp hα with ⟨a, ha⟩ | ⟨a, b, hab, he⟩
  · rw [ha, OrthogonalMatrix.sum_weightCoord_mul]
    cases a <;> simp [OrthogonalMatrix.sgn, OrthogonalMatrix.index] <;> omega
  · rw [he]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, OrthogonalMatrix.sum_weightCoord_mul]
    cases a <;> cases b <;> simp [OrthogonalMatrix.sgn, OrthogonalMatrix.index] at hab ⊢ <;> omega

/-- The full determinant-one group of the split odd form with the diagonal torus
and the cocharacter of successive exponents `n,...,1`. -/
def chart [CharZero F] : LocalGroup.RationalChart F where
  G := OddOrthogonalMatrix.groupScheme (Fin n) F
  reductive := isConnectedReductive_charZero (Fin n) F
  T := 𝕋
  i := D
  maximal := (isMaximalTorus_diagonalTorus_charZero (Fin n) F).isMaximalSplitTorus
    (isSplitSubtorus_diagonalTorus (Fin n) F).1
  ν := weights F n (fun i => (n : ℤ) - i.val)
  generic := generic F n

end Langlands.Endoscopy.SplitBC.OddOrthogonal

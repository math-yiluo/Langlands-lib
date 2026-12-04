import Langlands.Global.AdelicWeakOrthogonalityRankZero

/-! # Matrix rank for a proper parabolic in a standard Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

/-- A proper parabolic in a standard Levi rules out a closed matrix realization of size
zero: in size zero every standard parabolic index is the full index. -/
theorem positive_matrixRank_of_proper_nestedParabolic (hproper : I < J)
    (hrho : IsClosedSubgroup rho) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst N
    have hI := fam.standardIndex_eq_top_of_rank_zero rho hrho I
    have hJ := fam.standardIndex_eq_top_of_rank_zero rho hrho J
    rw [hI, hJ] at hproper
    exact (lt_irrefl _ hproper).elim
  · exact hN

end Langlands.Global.StandardParabolicFamily

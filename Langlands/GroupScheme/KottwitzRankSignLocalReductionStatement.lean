import Langlands.GroupScheme.KottwitzRankSignLocalStatement

/-! # Reduction of the finite-place sign comparison to local diagonals -/

universe u
namespace Langlands.GroupScheme

/-- It suffices to compare a single pair of local diagonals. -/
def KottwitzRankSignLocalReductionStatement : Prop :=
  KottwitzRankSignLocalStatement.{u} → KottwitzRankSignHilbertStatement.{u}

end Langlands.GroupScheme

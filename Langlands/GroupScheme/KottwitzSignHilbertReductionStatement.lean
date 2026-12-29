import Langlands.GroupScheme.KottwitzRankSignHilbertStatement

/-! # Reduction of the Kottwitz product formula to the finite-place Hilbert sign -/

universe u
namespace Langlands.GroupScheme

/-- A comparison at individual finite places suffices for global sign reciprocity. -/
def KottwitzSignHilbertReductionStatement : Prop :=
  KottwitzRankSignHilbertStatement.{u} → KottwitzSignProductFormulaStatement.{u}

end Langlands.GroupScheme

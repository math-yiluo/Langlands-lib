import Langlands.BushnellKutzko.SupercuspidalSimpleTypeExistenceStatement
import Langlands.BushnellKutzko.SplitTypeExistenceProof
import Langlands.BushnellKutzko.PositiveLevelSplitTypeJacquetProof
import Langlands.BushnellKutzko.ZeroSecondLevelSplitTypeJacquetProof

/-! # Every irreducible supercuspidal representation contains a simple type -/

namespace Langlands.BushnellKutzko

universe uF uπ uρ

/-- **BK93 (8.4.1), existence.** Every irreducible supercuspidal representation of
`GL_n(F)` contains a simple type. A representation containing no simple type would
contain a split type by (8.1.5), and then (8.2.5)(iv) or (8.3.3) would give a nonzero
Jacquet module for a proper block parabolic, contrary to supercuspidality. -/
theorem supercuspidalSimpleTypeExistence :
    SupercuspidalSimpleTypeExistenceStatement.{uF, uπ, uρ} := by
  intro F _ _ _ _ n hn ψF hψ π hπ
  obtain ⟨hirr, hadm, hvan⟩ := hπ
  by_contra hno
  obtain ⟨K, ρ, hsplit, hcont⟩ :=
    splitTypeExistence.{uF, uπ, uρ} F n hn ψF hψ π hirr hno
  obtain ⟨B, hB, g, hne⟩ : ∃ B : GeneralLinear.BlockShape n, B.parabolic F ≠ ⊤ ∧
      ∃ g : GeneralLinear n F,
        ¬ Subsingleton (Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)) := by
    rcases hsplit with hpos | hzero
    · exact positiveLevelSplitTypeJacquet.{uF, uπ, uρ} F n hn ψF hψ π hirr hadm K ρ hpos hcont
    · exact zeroSecondLevelSplitTypeJacquet.{uF, uπ, uρ} F n hn ψF hψ π hirr hadm K ρ hzero
        hcont
  exact hne (hvan B hB g)

end Langlands.BushnellKutzko

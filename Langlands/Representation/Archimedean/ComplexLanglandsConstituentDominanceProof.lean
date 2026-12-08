import Langlands.Representation.Archimedean.ComplexLanglandsConstituentDominance
import Langlands.Representation.Archimedean.ComplexDominanceProperSubmodule

/-! # Proof of complex Langlands constituent dominance -/

namespace Langlands.Archimedean

set_option autoImplicit false

universe uV

/-- Real exponents of a complex Langlands parameter are dominated by those of the
standard module in which the corresponding irreducible representation occurs. -/
theorem complexLanglandsConstituentDominance :
    ComplexLanglandsConstituentDominanceStatement.{uV} := by
  intro n ds es hds hes hD hE V _ _ ρ π _ hirr _ W hW q hq p hp0 hp
  have hle := ComplexDominance.prefix_le hds hes hD hE hirr hW hq hp hp0
  exact ⟨ComplexDominance.sum_exponents_eq hds hes hW hq hp hp0, hle,
    fun hWtop => ComplexDominance.exists_prefix_lt hes hE hirr hW hq hp hp0 hWtop hle⟩

end Langlands.Archimedean

import Langlands.Ngo.Counting.ScaledExtensionComparison
import Langlands.Ngo.Counting.ExtensionMassProof
import Langlands.Ngo.Counting.ScaledDegreeComparisonProof

/-! # Descent of scaled rational quotient counts over finite extensions -/

namespace Langlands.Ngo.Counting

universe u v

/-- The scaled identity in sufficiently large extensions holds over every finite
extension, and each action has a unique normalized rational mass there. -/
theorem scaledExtensionComparison : ScaledExtensionComparisonStatement.{u, v} := by
  intro k _ _ G G' _ _ _ _ X X' _ _ a a' hqc hlat hqc' hlat' K _ _ χ χ' hχ hχ' hfin hfin'
  obtain ⟨hf, hf', compare⟩ :=
    scaledDegreeComparison.{u, v} k G G' X X' a a' hqc hlat hqc' hlat'
  have mass (E : Type u) [Field E] [Algebra k E] [Finite E] :=
    extensionMass k G X a hqc K χ hχ E (hf _ Module.finrank_pos)
  have mass' (E : Type u) [Field E] [Algebra k E] [Finite E] :=
    extensionMass k G' X' a' hqc' K χ' hχ' E (hf' _ Module.finrank_pos)
  constructor
  · intro E _ _ _
    exact ⟨⟨_, (mass E _).mpr rfl, fun m hm => (mass E m).mp hm⟩,
      ⟨_, (mass' E _).mpr rfl, fun m hm => (mass' E m).mp hm⟩⟩
  · intro b b' N hlarge E _ _ _ m m' hm hm'
    rw [(mass E m).mp hm, (mass' E m').mp hm']
    refine compare K χ χ' hχ hχ' hfin hfin' b b' N ?_ _ Module.finrank_pos
    intro n hn hN
    let L := FiniteField.galoisExtension k n
    have : Finite L := Module.finite_of_finite k
    have hL : Module.finrank k L = n := FiniteField.finrank_galoisExtension k n hn.ne'
    obtain ⟨x, y, hx, hy, hxy⟩ := hlarge L (hL.symm ▸ hN)
    rw [(mass L x).mp hx, (mass' L y).mp hy] at hxy
    simpa only [hL] using hxy

end Langlands.Ngo.Counting

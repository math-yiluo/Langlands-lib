import Langlands.Stabilization.Global.HeckeConstituent

/-! # Automorphic occurrence detected by a nonzero pair trace -/

set_option autoImplicit false

namespace Langlands.Stabilization.Global

universe v w

theorem heckeConstituent : HeckeConstituentStatement.{v,w} := by
  intro F _ _ X _ _ K ram I T S d O hforms V hr ν c a φ ha hφ hne
  obtain ⟨i, hi, hchar⟩ := HeckeShellTypes.nonzero_part (X := X) S d V ν c φ hne
  obtain ⟨hd, hν, hc⟩ := HeckeConstituent.labels S hi
  obtain ⟨Y, Z, h, ⟨M⟩⟩ := hforms i hd
  refine ⟨⟨Y, Z, h, ?_, ?_⟩, i, hd, hν, hc, hchar⟩
  · exact HeckeConstituent.simultaneous ha.level h M hφ hchar
  · exact fun p hp => HeckeConstituent.eigen_mod S h M hr hc ha hp

end Langlands.Stabilization.Global

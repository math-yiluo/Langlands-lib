import Langlands.Stabilization.Global.HeckeShellTypes

namespace Langlands.Stabilization.Global

universe v w

/-- At a fixed Hecke bound, one finite set contains the spectral pairs visible
on any bounded test up to the given imaginary size. -/
theorem heckeShellTypes : HeckeShellTypesStatement.{v,w} := by
  intro F _ _ X _ _ T K ram I C S N d hd V hV b R
  obtain ⟨U, hU⟩ := HeckeShellTypes.infinite_type.{v} C b
  obtain ⟨J, hJ, hbi⟩ := HeckeShellTypes.finite_level C b V
  have hfin := hd.finite_labels V hV (max 1 R) (lt_max_of_lt_left zero_lt_one) U J hJ
  refine ⟨hfin.toFinset, ?_⟩
  intro f hf ν c hν htrace
  obtain ⟨i, hi, hχ⟩ := HeckeShellTypes.nonzero_part S d V ν c f htrace
  exact hfin.mem_toFinset.mpr
    ⟨hν.trans (le_max_right _ _), i, hi, hU (S.rep i) f hf hχ, f, hbi f hf, hχ⟩

end Langlands.Stabilization.Global

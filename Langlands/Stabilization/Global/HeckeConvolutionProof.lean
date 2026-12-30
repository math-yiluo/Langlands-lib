import Langlands.Stabilization.Global.HeckeConvolution

/-! # Spherical convolution on partial adelic traces -/

set_option autoImplicit false

namespace Langlands.Stabilization.Global
open Spectral

universe v w

/-- A single level test represents the convolution and gives the Satake
multiplier on every partial trace whose outside character is realized. -/
theorem heckeConvolution : HeckeConvolutionStatement.{v,w} := by
  intro F _ _ X _ _ T K ram I e he S d V f h
  obtain ⟨g, hg, hchar⟩ := HeckeConvolution.character.{v} (K := K) e he f h
  refine ⟨g, hg, ?_⟩
  intro ν c p hp
  rw [HeckeBiInvariant.trace_part, HeckeBiInvariant.trace_part, ← tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases hi : (S.rep i).HasSphericalLabel K V c
  · rw [hchar (S.rep i) c p hp hi, mul_left_comm]
  · simp [AdelicSpectrum.part, hi]

end Langlands.Stabilization.Global

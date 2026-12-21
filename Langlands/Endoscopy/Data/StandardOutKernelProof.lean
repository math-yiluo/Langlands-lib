import Langlands.Endoscopy.Data.Out
import Langlands.Endoscopy.Data.StandardOutKernel.EllipticReplacement
import Langlands.Endoscopy.Data.StandardOutKernel.EllipticCompact
import Langlands.Endoscopy.Data.StandardOutKernel.CompactCentralizer

/-! # `Out(G') = Aut(G')/Ĝ'` for standard endoscopic data -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic

universe u

/-- For standard endoscopic data of a reductive matrix model, an element of `Ĝ` commuting with
every element of `Ĝ'` lies in `Ĝ'`. -/
theorem StandardOutKernel.mem_dual_of_commute {W : Type u} [Group W] [TopologicalSpace W]
    {L : MatrixLGroup W} (hR : L.IsReductiveModel) (D : StandardEndoscopicDatum L)
    {g : ComplexGL L.untwisted.n} (hg : g ∈ L.untwisted.dual)
    (hc : ∀ z : ComplexGL L.untwisted.n, z ∈ D.dual → z * g = g * z) : g ∈ D.dual := by
  let s : ComplexGL L.n := D.s
  have hs : s ∈ L.dual := by
    have h : s * (1 : ComplexGL L.n)⁻¹ ∈ L.dual := D.s_mem
    simpa using h
  obtain ⟨Q, mu, s', hs'L, hmu, hs'Q, hiff⟩ :=
    StandardOutKernel.exists_elliptic_replacement hR.1 hs D.semisimple
  obtain ⟨H, hH, hle, hs'H⟩ :=
    StandardOutKernel.exists_compact_subgroup_of_elliptic hR.1 Q mu hmu hs'L hs'Q
  have hset : {x : ComplexGL L.n | x ∈ L.dual ∧ s' * x = x * s'} =
      {x : ComplexGL L.n | x ∈ L.dual ∧ s * x = x * s} := by
    ext x
    exact and_congr_right fun _ => (hiff x).symm
  have hmem : ∀ x : ComplexGL L.n,
      x ∈ D.dual ↔ x ∈ connectedComponentIn {x | x ∈ L.dual ∧ s' * x = x * s'} 1 := by
    intro x
    rw [hset]
    exact D.mem_dual_iff
  refine (hmem g).2 (hR.mem_connectedCentralizer_of_compact H hH hle hs'H hg fun x hx => ?_)
  exact (hc x ((hmem x).2 hx)).symm

/-- Kottwitz–Shelstad §2.1: for standard endoscopic data of a reductive matrix model the kernel
of `Aut(G') → Out(G')` is `Ĝ'`. -/
theorem standardOutKernel : StandardOutKernelStatement.{u} := by
  intro W _ _ L D hR
  refine le_antisymm (fun x hx => ?_) D.dual_le_outKernel
  obtain ⟨hxaut, h, hh, hconj⟩ := hx
  have hhL : h ∈ L.dual := D.dual_le hh
  have hxL : x ∈ L.dual := hxaut.1
  have hg : h⁻¹ * x ∈ D.dual := by
    refine StandardOutKernel.mem_dual_of_commute hR D
      (L.dual.mul_mem (L.dual.inv_mem hhL) hxL) fun z hz => ?_
    have h1 := hconj z hz
    calc z * (h⁻¹ * x) = h⁻¹ * (h * z * h⁻¹) * x := by group
      _ = h⁻¹ * (x * z * x⁻¹) * x := by rw [h1]
      _ = h⁻¹ * x * z := by group
  simpa using D.dual.mul_mem hh hg

end Langlands.Endoscopy.Data

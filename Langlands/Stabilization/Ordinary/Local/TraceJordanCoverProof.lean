import Langlands.Stabilization.Ordinary.Local.TraceJordanCover
import Langlands.Stabilization.Ordinary.Local.OrbitalTraceParameterProof
import Langlands.Stabilization.Geometric.Descent.JordanPart
import Langlands.TraceFormula.GeometricKernel.RationalJordan

/-! # Finite orbit covers by rational Jordan decomposition -/

open Langlands.Global Langlands.Endoscopy.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.TraceFormula.GeometricKernel
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

private theorem component_jordan {K : Type} [Field K] [CharZero K] (C : Component K)
    (x : C.points) : ∃ y, C.HasSemisimplePart x y := by
  obtain ⟨y, u, he, hc, hy, hu⟩ := exists_rational_jordan C.reductive x
  refine ⟨y, ?_, u, hu, hc, he.symm⟩
  intro n ρ
  have h := hy n (ρ.baseChange (baseMap K (AlgebraicClosure K)))
  rw [RealCompactForm.rationalMatrix_baseChange_extend] at h
  exact h

private theorem conjugate_product {G : Type} [Group G] (x a b z g h u : G)
    (hz : ∀ r, Commute z r) (ha : Commute a h)
    (hx : g * x * g⁻¹ = z * a * u) (hu : u = h⁻¹ * b * h) :
    x = z * ((h * g)⁻¹ * (a * b) * (h * g)) := by
  calc
    x = g⁻¹ * (g * x * g⁻¹) * g := by group
    _ = g⁻¹ * z * (a * h⁻¹) * b * h * g := by rw [hx, hu]; group
    _ = z * ((h * g)⁻¹ * (a * b) * (h * g)) := by
      rw [← (hz g⁻¹).eq, ha.inv_right.eq]
      group

theorem traceJordanCover : TraceJordanCoverStatement.{s} := by
  classical
  intro F _ _ v H i J n ρ π D S U hS hU
  refine ⟨D.biUnion (fun t => (S t).biUnion (fun a => (U a).image (a * ·))), ?_, ?_⟩
  · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun a _ => Finset.card_image_le)
  intro x hx
  obtain ⟨y, hy⟩ := component_jordan (H.C i) x
  have : IsTopologicalRing (AtPlace F (Sum.inr v)) :=
    inferInstanceAs (IsTopologicalRing (FiniteCompletion F v))
  have he : π x = π y := (orbitalTraceParameter _ (H.C i) J n ρ).2.2.1 x y hy
  obtain ⟨a, ha, hsa, z, g, _, hg⟩ := hS (π x) hx y hy.1 he.symm
  have hj := hy.conj g
  have hc : MulAut.conj g y = H.embed i z * a := by
    rw [MulAut.conj_apply, hg, ← mul_assoc, ← (H.central i z g).eq]
    group
  rw [hc] at hj
  obtain ⟨_, u, hu, hau, heq⟩ := hj
  have hcomm : Commute a u := by
    apply mul_left_cancel (a := H.embed i z)
    rw [← mul_assoc, hau.eq, ← mul_assoc, ← (H.central i z u).eq, mul_assoc]
  obtain ⟨b, hb, h, hh, hequ⟩ := hU (π x) hx a ha hsa u hu hcomm
  refine ⟨a * b, Finset.mem_biUnion.mpr ⟨π x, hx, Finset.mem_biUnion.mpr
    ⟨a, ha, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩, z, h * g, Subgroup.mem_top _, ?_⟩
  exact conjugate_product x a b _ g h u (H.central i z) hh heq hequ

end Langlands.Stabilization.Ordinary.Local

import Langlands.Stabilization.Ordinary.Local.InvariantDefectGermExpansion
import Langlands.Stabilization.Ordinary.Local.IntermediateGermCancellationProof
import Langlands.Stabilization.Ordinary.Local.GermCentreRowsProof

/-! # Representing and recovering the diagonal part of the weighted defect -/

open Filter Topology Langlands.GroupScheme Langlands.Endoscopy
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false
universe w

namespace Langlands.Stabilization.Ordinary.Local

private theorem expand_dist {A : Tests.{0,0}} {B : Submodule ℂ (Dist A)}
    (c : Module.Dual ℂ (Dist A)) {J : Type w} [Fintype J] (b : Module.Basis J ℂ B)
    {x : Dist A} (hx : x ∈ B) : c x = ∑ j, rowGermCoord b x j * c (b j).val := by
  have h := congrArg (c.comp B.subtype) (b.sum_repr ⟨x, hx⟩)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simp only [rowGermCoord, dite_eq_left hx]
  exact h.symm

private theorem linear_test (A T : Tests.{0,0}) (R : Filter A.Index)
    (B : Submodule ℂ (Dist A)) [FiniteDimensional ℂ B]
    (g : Dist A →ₗ[ℂ] Dist A) (h : RowDiagonalLaw.{0,0,0} A R B A.eval g)
    (E : Dist A →ₗ[ℂ] Dist T) :
    ∃ ε : T.Q →ₗ[ℂ] A.Test, ∀ f : T.Q, ∀ δ ∈ B, δ (A.classOf (ε f)) = E δ f := by
  let b := Module.finBasis ℂ B
  obtain ⟨t, ht⟩ := (h _ b).1
  let r : T.Q →ₗ[ℂ] (Fin (Module.finrank ℂ B) → ℂ) := LinearMap.pi fun j => E (b j).val
  refine ⟨t.comp r, ?_⟩
  intro f δ hδ
  have he : B.subtype.flip (A.classOf (t (r f))) = (E.flip f).comp B.subtype := by
    apply b.ext
    exact (ht (r f)).1
  exact DFunLike.congr_fun he ⟨δ, hδ⟩

theorem invariantDefectGermExpansion : InvariantDefectGermExpansionStatement.{w} := by
  intro F _ _ _ _ _ X M t L D U P Q hp hq H _ m C gE g hex V O hO A B R E d
  have hg := (germCentreCut F M D V O hO).2.2.2.2.1
  obtain ⟨_, hfin, hrows⟩ := germCentreRows.{0} F X M L D V O hO
  obtain ⟨hin, hdiag, hrec⟩ := hrows D.ordinary hg
  have hm : ∀ᶠ i in R, D.ordinary (A.eval i) ∈ B := (hin B).mp le_rfl
  have hd (f : X.tests.Q) : ∀ᶠ i in R, d i f = E (D.ordinary (A.eval i)) f := by
    have he := ((intermediateGermCancellation F X M t L D P Q hp hq H m).2 C U gE g hex f).2
    have hr : R ≤ regularNear A D.index {D.c} ⊓ 𝓟 L.L.regular :=
      inf_le_inf inf_le_left le_rfl
    filter_upwards [he.filter_mono hr] with i hi
    exact sub_eq_iff_eq_add'.mpr hi
  have recov (f : X.tests.Q) (q : A.Q) :
      (∀ᶠ i in R, A.eval i q = d i f) ↔ ∀ δ ∈ B, δ q = E δ f := by
    refine Iff.trans ?_ (hrec (E.flip f) q)
    exact eventually_congr ((hd f).mono fun i hi => iff_of_eq (congrArg (A.eval i q = ·) hi))
  have : FiniteDimensional ℂ B := hfin
  obtain ⟨ε, hε⟩ := linear_test A X.tests R B D.ordinary hdiag E
  refine ⟨hfin, ⟨ε, fun f => ⟨hε f, (recov f _).mpr (hε f)⟩⟩, ?_⟩
  intro f
  refine ⟨?_, recov f, ?_⟩
  · intro J _ b
    filter_upwards [hd f, hm] with i hi hmem
    exact hi.trans (expand_dist (E.flip f) b hmem)
  intro htop
  have hz : ∀ᶠ i in R, d i f = E (A.eval i) f := by
    filter_upwards [htop] with i hi
    simp only [d, LinearMap.sub_apply, hi, sub_self, sub_zero]
  constructor
  · intro ha
    have he := (recov f 0).mp ((hz.and ha).mono fun i hi =>
      (map_zero _).trans (hi.1.trans hi.2).symm)
    exact fun δ hδ => (he δ hδ).symm.trans (map_zero _)
  intro ha
  have he := (recov f 0).mpr fun δ hδ => (map_zero δ).trans (ha δ hδ).symm
  filter_upwards [he, hz] with i hi hi'
  exact hi'.symm.trans (hi.symm.trans (map_zero _))

end Langlands.Stabilization.Ordinary.Local

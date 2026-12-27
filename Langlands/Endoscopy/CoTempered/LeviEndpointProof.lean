import Langlands.Endoscopy.CoTempered.LeviEndpoint
import Langlands.Endoscopy.CoTempered.LeviCyclesProof

/-! # The unshifted orthogonal endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis MeasureTheory
open Classification.PacketTable.Transfers.Operators
open scoped Classical TensorProduct
universe u v w i g r o a

namespace LeviEndpoint
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x}

private theorem zero_det (hx : x.G = Index.splitEven 0) (s : A (B.P x).I) :
    (B.P x).family.det s = 0 := by
  have hd := B.degree x
  rw [hx, ECR.Catalog.dimension] at hd
  change _ = 0 at hd
  rw [Multiset.sum_eq_zero_iff] at hd
  have hs : s = 0 := by
    funext j
    have hj : (B.P x).block j ∈ (B.P x).blocks := by
      unfold ECR.Parameter.blocks ECR.Catalog.expand
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
        (Multiset.mem_map_of_mem _ (Finset.mem_univ j)))))
    exact ((B.P x).family.pos j).ne' (hd _ (Multiset.mem_map_of_mem _ hj)) |>.elim
  rw [hs, map_zero]

private theorem component (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0)
    (z : (B.group x).X) : B.S.component (B.P x).group z = 0 := by
  let : Subsingleton (B.group x).X := hB _ ((B.group_eq x).trans hx)
  rw [Subsingleton.elim z 1]
  exact ite_eq_left (show (1 : (B.group x).X) ∈ (B.group x).identity from one_mem _)

private def twist (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0) :
    B.S.DetTwist (B.P x).group where
  twist := Equiv.refl _
  involutive := fun _ => rfl
  trace := by
    intro π d f hf
    by_cases h : d = 0
    · simp [h]
    have hf0 : (f : SchwartzBruhat (B.group x).X) = 0 := by
      refine Subtype.ext (funext fun z => hf z ?_)
      rw [component hB hx]
      exact Ne.symm h
    change (B.group x).theta π f = _ * (B.group x).theta π f
    rw [hf0, map_zero, mul_zero]

private def action (hB : B.TrivialEndpoint) (hx : x.G = Index.splitEven 0) :
    (twist hB hx).PacketAction (B.packet x) where
  perm := Equiv.refl _
  label := fun _ => rfl
  weight := by
    intro j s
    rw [zero_det hx s, AddChar.map_zero_eq_one, one_mul]
    rfl

set_option maxHeartbeats 1600000 in
private theorem compatible (F : R.LeviFactors p) (hB : B.TrivialEndpoint)
    (hx : p.residual.G = Index.splitEven 0) (w : p.Weyl) (s : A (B.P p.residual).I) :
    R.DetCompatible p w s 1 := by
  intro _
  let := F.countRes
  have reg : (B.group p.residual).haar.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine ⟨(Tempered.residualSpectrum B p.residual reg).2.1,
    (component hB hx 1).trans (zero_det hx s).symm, twist hB hx, action hB hx, fun j => ?_⟩
  dsimp only
  refine ⟨LinearEquiv.refl ℂ _, ?_, ?_⟩
  · intro y v
    rw [component hB hx y, AddChar.map_zero_eq_one, one_smul]
    rfl
  · intro v
    simp only [LinearEquiv.refl_toLinearMap]
    erw [TensorProduct.map_id]
    rfl

end LeviEndpoint
open LeviEndpoint

set_option maxHeartbeats 1800000 in
/-- The two trace computations use the same formal row index at O(0). -/
theorem leviEndpoint : LeviEndpointStatement := by
  intro W _ _ K B D R x p F U hB hx
  refine ⟨?_, ?_, fun w s => ⟨zero_det hx s, ?_, compatible F hB hx w s, ?_⟩⟩
  · let := hB _ ((B.group_eq p.residual).trans hx)
    rw [PacketTable.pointIndex, Subgroup.index_eq_one, Subgroup.eq_top_iff']
    intro z
    rw [Subsingleton.elim z 1]
    exact one_mem _
  · rw [B.kind, B.group_eq, hx]
    rfl
  · intro h
    apply ECR.Spectrum.support_of_component
    intro z hz
    exact (hz ((component hB hx z).trans (zero_det hx s).symm)).elim
  · intro hl hθ T
    obtain ⟨M⟩ := T.matched hl hθ
    choose z hz using fun c => (leviSigned R p U hl c (R.inducing_admissible p c)
      (R.inducing_simple p c)).2.1 w ((B.P p.residual).family.centralRelations.mkQ s)
    refine ⟨1, Or.inl rfl, compatible F hB hx w s, fun h hh => ?_⟩
    obtain ⟨n, k, hm, hr, hj⟩ := M.product h hh
    refine ⟨n, k, hm, hr, fun f => ?_⟩
    have eq : F.trace w s 1 M.f h = M.stable M.g * ∑ j, (D.E p.residual s).value (k j) :=
      M.normalization _ M.g n k hj
    rw [LeviProduct.factor F hz, M.comparison] at eq
    rw [LeviProduct.factor F hz, mul_left_cancel₀ M.nonzero eq]

end Langlands.Endoscopy.CoTempered

import Langlands.Endoscopy.Classification.LocalPrincipalCutDepth
import Langlands.Endoscopy.Classification.LocalPrincipalBlockChamber

/-! # Positive principal levels and chambers on a GL cut -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PacketTable.GLComparison
open Langlands.GeneralLinear HarmonicAnalysis TwistedAubert Aubert.ActualCutComplex BaseChange PrincipalCuts
universe u v w i g r o a b d

set_option maxHeartbeats 1600000 in
theorem cutRay : CutRayStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y s hs P
  let := H.topology
  let := H.valuativeRel
  let := H.localField
  let A := Aubert.ActualCutComplex.shape s
  dsimp only
  intro hθ hl hlevel c hfix hc φ
  let ι := (A.leviEmbedding E.Carrier).comp P.e.toMonoidHom
  have hi : IsClosedEmbedding ι :=
    (A.isClosed_leviSubgroup E.Carrier).isClosedEmbedding_subtypeVal.comp
      ((A.leviEquivContinuous E.Carrier).toHomeomorph.isClosedEmbedding.comp
        P.e.toHomeomorph.isClosedEmbedding)
  have hr : ι.range = A.leviSubgroup E.Carrier := by
    ext g
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨P.e m,rfl⟩
    · rintro ⟨m,rfl⟩
      exact ⟨P.e.symm m, congrArg (A.leviEmbedding E.Carrier) (P.e.apply_symm_apply m)⟩
  have hδ : {m | P.weight m = 1} ∈ 𝓝 (1 : P.M.X) := by
    have hker := (H.isOpen_ker_leviHalfModulus A).preimage P.e.continuous
    refine mem_of_superset (hker.mem_nhds (x := 1) ?_) ?_
    · change P.e 1 ∈ (H.leviHalfModulus A).ker
      rw [map_one]
      exact (H.leviHalfModulus A).ker.one_mem
    · intro m hm
      change H.leviHalfModulus A (P.e m) = 1 at hm
      change (((H.leviHalfModulus A (P.e m))⁻¹ : ℂˣ) : ℂ) = 1
      rw [hm, inv_one, Units.val_one]
  let a : Subgroup.center P.M.X :=
    ⟨P.e.symm (A.blockScalarLevi E.Carrier c), Subgroup.mem_center_iff.mpr (by
      intro m
      apply P.e.injective
      rw [map_mul, map_mul, P.e.apply_symm_apply]
      exact (A.blockScalarLevi_commute E.Carrier c (P.e m)).symm)⟩
  have hae : P.e a.val = A.blockScalarLevi E.Carrier c := P.e.apply_symm_apply _
  have ha : ι a.val = A.blockScalar E.Carrier c := congrArg (A.leviEmbedding E.Carrier) hae
  have hdiag (m : P.M.X) : Y.target.symm (P.data.chart.i m) = ι m := by
    rw [P.diagonal, Y.target.symm_apply_apply]
    rfl
  have hlevi (g) : g ∈ P.data.chart.i.toMonoidHom.range ↔
      Y.target.symm g ∈ A.leviSubgroup E.Carrier := by
    rw [← hr]
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨m,(hdiag m).symm⟩
    · rintro ⟨m,hm⟩
      exact ⟨m,Y.target.symm.injective ((hdiag m).trans hm)⟩
  have hu (g) : g ∈ P.data.chart.U ↔ Y.target.symm g ∈ A.unipotentSubgroup E.Carrier := by
    rw [← P.radical, Y.target.apply_symm_apply]
  have ht (g) : Y.target.symm ((D.gl x).twist g) = Y.X.θ (Y.target.symm g) := by
    apply Y.target.injective
    rw [Y.newTwist, Y.target.apply_symm_apply, Y.target.apply_symm_apply]
  have hu' (g) : (D.gl x).twist g ∈ P.data.chart.U ↔ g ∈ P.data.chart.U := by
    rw [hu, hu, ht]
    have h := Y.X.m.radical s (Y.target.symm g)
    rw [hs] at h
    exact h.symm
  obtain ⟨π,hπ⟩ := Iwasawa.exists_isUniformizingElement E.Carrier
  filter_upwards [eventually_gt_atTop 0,
    eventually_deep A c hc (M := P.M) ι hi hr P.weight hδ a ha φ] with j hj hdeep
  obtain ⟨R,hR,hcomp⟩ := hdeep
  let C : P.Level φ :=
    { na := nonarch_of_matrix_embedding (M := P.M) ι hi.isEmbedding
      a := a
      data := R }
  refine ⟨C, hR, hae, hcomp, ?_⟩
  intro S hS hφ
  have hK (g) : g ∈ C.ambient ↔ Y.target.symm g ∈ rankPrincipalLevel E.Carrier x.G.degree j := by
    rw [← hR]
    rfl
  obtain ⟨hB,hcompact⟩ := blockLevels_of_equiv A c hc P.data Y.target.symm C.ambient j hj
    hlevi hu hu' (fun g => by rw [ht]; exact hl _) hK
    (fun i hi g => by rw [ht]; exact hlevel i hi _)
  have hz (k : ℕ) : (D.gl x).twist (P.data.chart.i (a ^ k).val) =
      P.data.chart.i (a ^ k).val := by
    apply Y.target.symm.injective
    rw [ht, hdiag, Subgroup.coe_pow, map_pow, ha, map_pow, hfix]
  have hza (k : ℕ) : Y.target.symm (P.data.chart.i (a ^ k).val) = A.blockScalar E.Carrier (c ^ k) := by
    rw [hdiag, Subgroup.coe_pow, map_pow, ha, map_pow]
  have hcover : ∀ h, φ h ≠ 0 → ∀ m, m * h⁻¹ ∈ P.data.level C.ambient → m ∈ S := by
    intro h hh m hm
    apply hφ
    have hm' : Y.target.symm (P.data.chart.i (m * h⁻¹)) ∈ R.K.toSubgroup := hm
    rw [hdiag] at hm'
    have he := R.invariant.1 ⟨m * h⁻¹,hm'⟩ h
    change φ (m * h⁻¹ * h) = φ h at he
    rw [inv_mul_cancel_right] at he
    exact he ▸ hh
  exact Descent.blockChamber P.data A _ C.ambient j hB hcompact hθ π hπ
    (fun k => a ^ k) (fun k => c ^ k) hz hza (strict_block_ratios A c hc) φ S hS hcover

end Langlands.Endoscopy.Classification.PacketTable.GLComparison

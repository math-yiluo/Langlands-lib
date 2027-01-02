import Langlands.Representation.RealReductive.OppositeCoordinateBoundStatement
import Langlands.Representation.RealReductive.GenericStabilizerProof
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

/-! # Compact control of opposite coordinates by the compression determinant -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Set Langlands.LinearLieGroup Langlands.Archimedean
open scoped Pointwise

open private oppositeAdCompression oppositeAdCompression_det oppositeTraceEquiv
  oppositeTraceLinear continuous_ad_eval from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeRadicalGrowth
open private oppositeRayConj oppositeLogBall isCompact_oppositeLogBall
  exists_oppositeRay_mem_logBall exists_splitCoord_lower_on_oppositeShell from
  Langlands.Representation.RealReductive.LanglandsClassification.OppositeXiIntegrability

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "N̄" => P.coverNbar (MonoidHom.id G)
local notation "V" => P.oppositePair.nilradical

private theorem opposite_sublevel_bound (a : ℝ) :
    ∃ K : Set N̄, IsCompact K ∧ ∀ n : N̄, P.rho (P.inductionSplitCoord (n : G)) ≤ a → n ∈ K := by
  classical
  obtain ⟨δ, hδ, B, hlow⟩ := exists_splitCoord_lower_on_oppositeShell P
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (a + B) / δ)
  have hm' := (div_lt_iff₀ hδ).mp hm
  let E (j : ℕ) : Set N̄ := oppositeRayConj P (j : ℝ) ⁻¹' (oppositeLogBall P)
  have hE (j : ℕ) : IsCompact (E j) :=
    (oppositeRayConj P (j : ℝ)).toHomeomorph.isCompact_preimage.mpr (isCompact_oppositeLogBall P)
  refine ⟨⋃ j ∈ Iic m, E j, (finite_Iic m).isCompact_biUnion (fun j _ => hE j), ?_⟩
  intro n hn
  have hex : ∃ j, n ∈ E j := exists_oppositeRay_mem_logBall P n
  have hmem := Nat.find_spec hex
  refine mem_iUnion₂.mpr ⟨Nat.find hex, ?_, hmem⟩
  rcases hj : Nat.find hex with _ | j
  · exact Nat.zero_le _
  · have hprev : n ∉ E j := Nat.find_min hex (by rw [hj]; omega)
    rw [hj] at hmem
    have hnext : oppositeRayConj P (j + 1 : ℝ) n ∈ (oppositeLogBall P) := by
      simpa only [E, Nat.cast_succ, mem_preimage] using hmem
    have h := (hlow j n hnext hprev).trans hn
    have hjm : (j : ℝ) + 1 ≤ m := le_of_mul_le_mul_left (by linarith) hδ
    exact_mod_cast hjm

private theorem continuous_opposite_det :
    Continuous (fun k : R.maximalCompact => (oppositeAdCompression P k).det ^ 2) := by
  classical
  let e := Module.finBasis ℝ V
  let L := (oppositeTraceEquiv P).symm.toLinearMap ∘ₗ oppositeTraceLinear P
  let M (k : R.maximalCompact) := LinearMap.toMatrix e e (oppositeAdCompression P k)
  have hM (i j : _) : Continuous (fun k => M k i j) := by
    simp only [M, LinearMap.toMatrix_apply]
    exact ((e.coord i).comp L).continuous_of_finiteDimensional.comp
      ((continuous_ad_eval (e j : A)).comp continuous_subtype_val.inv)
  have hd : Continuous (fun k => (oppositeAdCompression P k).det) := by
    simpa only [M, LinearMap.det_toMatrix] using (continuous_matrix hM).matrix_det
  exact hd.pow 2

private theorem opposite_det_pos (hp : P.IsMinimal) (g : G)
    (hg : ∀ X : A, X ∈ V → R.ad g⁻¹ X ∈ P.nilradical → X = 0)
    (k : R.maximalCompact) (hk : (k : G)⁻¹ * g ∈ P.inducingSubgroup) :
    0 < (oppositeAdCompression P k).det ^ 2 := by
  apply sq_pos_of_ne_zero
  intro hd
  obtain ⟨X, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hd)
  apply hne
  apply Subtype.ext
  apply hg _ X.property
  have hlie : (X : A) ∈ R.lieAlgebra := nilradical_le_lieAlgebra (P := P.oppositePair) X.property
  have he : oppositeTraceLinear P (R.ad (k : G)⁻¹ (X : A)) = 0 := by
    apply (oppositeTraceEquiv P).symm.injective
    rw [map_zero]
    exact hx
  have hz : R.ad (k : G)⁻¹ (X : A) ∈ P.parabolicSubalgebra := by
    apply (P.mem_parabolicSubalgebra_iff_traceForm_nilradical
      (R.ad_mem_lieAlgebra_of_mem _ hlie)).mpr
    intro Y hy
    exact LinearMap.congr_fun he ⟨Y, hy⟩
  have hn : IsNilpotent (R.ad (k : G)⁻¹ (X : A)) := by
    apply P.oppositePair.isNilpotent_of_ad_mem_nilradical (k : G)⁻¹
    rw [inv_inv, R.ad_ad_inv]
    exact X.property
  have hnil := P.mem_nilradical_of_isMinimal_of_isNilpotent hp hz hn
  have h := P.ad_mem_nilradical (P.inducingSubgroup.inv_mem hk) hnil
  rwa [← R.ad_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one] at h

/-- A positive lower bound on the compression determinant over all compact
representatives of the given point persists on a neighborhood. -/
theorem oppositeCoordinateBound : OppositeCoordinateBound.{u,v} := by
  intro A _ _ _ _ _ G _ _ _ R P hp g hg
  let : CompactSpace R.maximalCompact := R.compactSpace_maximalCompact
  let f (k : R.maximalCompact) := (oppositeAdCompression P k).det ^ 2
  let F := {k : R.maximalCompact | (k : G)⁻¹ * g ∈ P.inducingSubgroup}
  have hF : IsCompact F := (P.isClosed_inducingSubgroup.preimage
    (continuous_subtype_val.inv.mul (continuous_const (y := g)))).isCompact
  obtain ⟨b, hb, hmin⟩ := hF.exists_forall_le' P.continuous_opposite_det.continuousOn
    (fun k hk => P.opposite_det_pos hp g hg k hk)
  let C := {k : R.maximalCompact | f k ≤ b / 2}
  have hC : IsCompact C := (isClosed_le P.continuous_opposite_det continuous_const).isCompact
  let U := (Subtype.val '' C * (P.inducingSubgroup : Set G))ᶜ
  have hU : IsOpen U := (P.isClosed_inducingSubgroup.mul_left_of_isCompact
    (hC.image continuous_subtype_val)).isOpen_compl
  have hgu : g ∈ U := by
    rintro ⟨_, ⟨k, hk, rfl⟩, s, hs, he⟩
    have hm : b ≤ f k := hmin k (by
      change (k : G)⁻¹ * g ∈ P.inducingSubgroup
      rw [← he, inv_mul_cancel_left]
      exact hs)
    exact (not_le_of_gt (half_lt_self hb)) (hm.trans hk)
  obtain ⟨K, hK, hbound⟩ := P.opposite_sublevel_bound (-Real.log (b / 2) / 4)
  refine ⟨U, hU, hgu, K, hK, fun n s hns => hbound n ?_⟩
  let k := P.compactPart (n : G)
  let r := P.inducingPart (n : G)
  have hkr : (k : G) * (r : G) = n := P.compactPart_mul_inducingPart _
  have hk : b / 2 < f k := by
    by_contra! h
    apply hns
    exact ⟨_, ⟨k, h, rfl⟩, _, P.inducingSubgroup.mul_mem r.property s.property,
      by dsimp only; rw [← mul_assoc, hkr]⟩
  unfold f at hk
  rw [oppositeAdCompression_det P n k r hkr] at hk
  have hh := Real.log_le_log (half_pos hb) hk.le
  rw [Real.log_exp] at hh
  linarith

end Langlands.RealReductive.ParabolicPair

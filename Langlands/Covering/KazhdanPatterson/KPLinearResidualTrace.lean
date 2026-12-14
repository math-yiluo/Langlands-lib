import Langlands.Covering.KazhdanPatterson.KPLinearLevelTensor
import Langlands.Covering.KazhdanPatterson.KPCanonicalCuspidalTrace
import Langlands.Global.AdelicL2CuspidalDiscreteDecomposition
import Langlands.Representation.Unitary.DiscretePartCriteria
import Langlands.Representation.Unitary.DiscretePartHilbertSum
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

open Langlands.Analysis RestrictedTensor
open scoped _root_.InnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

section Split
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (C D : Submodule ℂ H) [CompleteSpace C] [CompleteSpace D] (A : H →L[ℂ] H)

private theorem traceClass_split (hle : C ≤ D) [CompleteSpace (D ⊓ Cᗮ : Submodule ℂ H)]
    (hc : Commute C.starProjection A) (hz : Commute (D ⊓ Cᗮ : Submodule ℂ H).starProjection A)
    (ht : IsTraceClass (C.orthogonalProjectionOnto ∘L A ∘L C.subtypeL))
    (hr : IsTraceClass ((D ⊓ Cᗮ : Submodule ℂ H).orthogonalProjectionOnto ∘L A ∘L
      (D ⊓ Cᗮ : Submodule ℂ H).subtypeL)) :
    IsTraceClass (D.orthogonalProjectionOnto ∘L A ∘L D.subtypeL) := by
  let extend (P : Submodule ℂ H) [CompleteSpace P] :=
    ((D.orthogonalProjectionOnto ∘L P.subtypeL) ∘L (P.orthogonalProjectionOnto ∘L A ∘L P.subtypeL)) ∘L
      (P.orthogonalProjectionOnto ∘L D.subtypeL)
  have he (P : Submodule ℂ H) [CompleteSpace P] (hp : Commute P.starProjection A) (x : D) :
      extend P x = D.orthogonalProjectionOnto (A (P.starProjection x.val)) := by
    change D.orthogonalProjectionOnto (P.starProjection (A (P.starProjection x.val))) = _
    have hp' : P.starProjection (A (P.starProjection x.val)) =
        A (P.starProjection (P.starProjection x.val)) := DFunLike.congr_fun hp.eq _
    rw [hp', Submodule.starProjection_eq_self_iff.mpr (P.starProjection_apply_mem _)]
  let Z := D ⊓ Cᗮ
  have ha : D.orthogonalProjectionOnto ∘L A ∘L D.subtypeL = extend C + extend Z := by
    apply ContinuousLinearMap.ext
    intro x
    have hmem : x.val - C.starProjection x.val ∈ Z :=
      ⟨D.sub_mem x.property (hle (C.starProjection_apply_mem _)), C.sub_starProjection_mem_orthogonal _⟩
    have hz' : x.val - C.starProjection x.val = Z.starProjection x.val := by
      symm
      apply Submodule.eq_starProjection_of_mem_orthogonal hmem
      rw [sub_sub_cancel]
      exact (Submodule.orthogonal_le (show Z ≤ Cᗮ from inf_le_right))
        (Submodule.le_orthogonal_orthogonal _ (C.starProjection_apply_mem _))
    rw [add_apply, he C hc, he Z hz, ← map_add, ← map_add, ← hz', add_sub_cancel]
    rfl
  rw [ha]
  exact isTraceClass_add _ _ (isTraceClass_sandwich _ _ _ ht) (isTraceClass_sandwich _ _ _ hr)

end Split

variable (K : Type) [Field K] [NumberField K]
  (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K G centralSplitTorusCharacter hPD hG
local notation "Disc" => discreteSpectrum K G hG
local notation "ρ₀" => canonicalL2RightAction K G centralSplitTorusCharacter hG
local notation "R" => canonicalL2BoundedRightAction hG
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K G)

/-- The noncuspidal orthogonal summand of the discrete automorphic spectrum. -/
def kpResidualSpace : Submodule ℂ L₂ := (Disc) ⊓ (Cusp)ᗮ

instance kpResidualSpace_complete : CompleteSpace (kpResidualSpace K G hPD hG) := by
  have hd : IsClosed ((Disc) : Set L₂) := Submodule.isClosed_topologicalClosure _
  exact (hd.inter (Cusp).isClosed_orthogonal).completeSpace_coe

local instance kpResidualCuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K G centralSplitTorusCharacter hPD hG).completeSpace_coe

theorem kpCuspidal_le_discrete [IsAffineHom G.X.hom] : (Cusp) ≤ (Disc) := by
  obtain ⟨s, hs, -, hd, -⟩ := canonicalFullAEL2CuspidalDiscreteDecomposition K G hPD hG
  rw [← hd]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  apply sSup_le
  intro P hp
  obtain ⟨-, hne, hcl, hi, hir⟩ := hs P hp
  exact le_discretePart ρ₀ ⟨hcl, hne, hi, hir⟩

private theorem cusp_inv : ∀ a, ∀ x ∈ Cusp, ρ₀ a x ∈ Cusp := fun a _ hx =>
  (canonicalFullAEL2CuspidalSubrepresentation K G centralSplitTorusCharacter hPD hG).apply_mem_toSubmodule a hx

theorem kpResidualSpace_invariant :
    ∀ a, ∀ x ∈ kpResidualSpace K G hPD hG, ρ₀ a x ∈ kpResidualSpace K G hPD hG := by
  have hn := norm_canonicalL2RightAction hG
  exact fun a x hx => ⟨discretePart_invariant ρ₀ hn a x hx.1,
    orthogonal_invariant (ρ := ρ₀) hn (cusp_inv K G hPD hG) a x hx.2⟩

variable (f : AdelicGroupPoints K G → ℂ) (hf : Integrable f Measure.haar)

private theorem integrated_comm (P : Submodule ℂ L₂) [CompleteSpace P]
    (hi : ∀ a, ∀ x ∈ P, ρ₀ a x ∈ P) : Commute P.starProjection (canonicalIntegratedAction K G hG f hf) := by
  have hn : ∀ a x, ‖R a x‖ = ‖x‖ := norm_canonicalL2RightAction hG
  have hm (x : L₂) : AEStronglyMeasurable (fun a => R a x) Measure.haar :=
    (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable
  exact integratedIsometricAction_comm Measure.haar R hn hm f hf P.starProjection (fun a =>
    (comp_starProjection_of_adjoint P (R a) (R a⁻¹) (inner_act_left hn a) (hi a) (hi a⁻¹)).symm)

/-- Only trace class on the residual summand remains for a smooth adelic test. -/
theorem kpDiscrete_traceClass_of_residual [IsAffineHom G.X.hom] (ht : IsAdelicTestFunction K G f)
    (hr : IsTraceClass ((kpResidualSpace K G hPD hG).orthogonalProjectionOnto ∘L
      canonicalIntegratedAction K G hG f hf ∘L (kpResidualSpace K G hPD hG).subtypeL)) :
    IsTraceClass (canonicalDiscreteIntegratedAction K G hG f hf) := by
  let : CompleteSpace ((Disc) ⊓ (Cusp)ᗮ : Submodule ℂ L₂) := kpResidualSpace_complete K G hPD hG
  exact traceClass_split (Cusp) (Disc) _ (kpCuspidal_le_discrete K G hPD hG)
    (integrated_comm K G hG f hf _ (cusp_inv K G hPD hG))
    (integrated_comm K G hG f hf _ (kpResidualSpace_invariant K G hPD hG))
    (kpCanonicalCuspidalCompression_traceClass K G hPD hG f hf ht) hr

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

section Level
open ArchimedeanUnitary ArchimedeanGL
variable (r : ℕ)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Res" => kpResidualSpace K GLG parabolicDynamic hGL
local notation "D₀" => discreteSpectrum K GLG hGL

/-- The residual operator of the smooth adelic tensor at a finite level. -/
def kpResidualLevelTensor (ψ : SmoothCompactKernel K (r+1))
    (U : OpenSubgroup (FiniteAdelicGL K (r+1))) (hU : IsCompact (U : Set (FiniteAdelicGL K (r+1)))) :
    (Res) →L[ℂ] (Res) :=
  (Res).orthogonalProjectionOnto ∘L canonicalIntegratedAction K GLG hGL
    (kpAmbientLevelTensor K r ψ U hU) (kpAmbientLevelTensor_integrable K r ψ U hU) ∘L (Res).subtypeL

theorem kpLevel_traceClass_of_residual [MeasurableSpace (InfiniteAdelicGL K (r+1))]
    [BorelSpace (InfiniteAdelicGL K (r+1))] (ν : Measure (InfiniteAdelicGL K (r+1))) [ν.IsHaarMeasure]
    (ψ : SmoothCompactKernel K (r+1)) (U : OpenSubgroup (FiniteAdelicGL K (r+1)))
    (hU : IsCompact (U : Set (FiniteAdelicGL K (r+1))))
    (hr : IsTraceClass (kpResidualLevelTensor K r ψ U hU)) :
    IsTraceClass ((D₀).orthogonalProjectionOnto ∘L
      (integratedKernel ν (kpAmbientArchAction K r) (kpAmbientArchAction_unitary K r) ψ *
        kpAmbientLevelProjection K r U) ∘L (D₀).subtypeL) :=
  kpAmbientLevelTensor_traceClass K r ψ U hU ν
    (kpDiscrete_traceClass_of_residual K GLG parabolicDynamic hGL _ _
      (kpAmbientLevelTensor_test K r ψ U hU) hr)

end Level
section RankTwo
open RankTwoMoments
local notation "D₂" => discreteSpectrum K
  (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K))
  (isConnectedReductive_generalLinear K (Fin (1+1)))

private theorem residual_discrete_tc_iff (B : CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1) :
    IsTraceClass (ordinaryDiscrete (K := K) B) ↔
      IsTraceClass ((D₂).orthogonalProjectionOnto ∘L B ∘L (D₂).subtypeL) := by
  unfold ordinaryDiscrete
  norm_num only

theorem kpRankTwoFixedLevelTraceClass_of_residual
    (hr : ∀ (F : Type) [Field F] [NumberField F] (ψ : ArchimedeanGL.SmoothCompactKernel F 2)
      (U : OpenSubgroup (FiniteAdelicGL F 2)) (hU : IsCompact (U : Set (FiniteAdelicGL F 2))),
      IsTraceClass (kpResidualLevelTensor F 1 ψ U hU)) : KPRankTwoFixedLevelTraceClassStatement := by
  intro F _ _ _ _ m _ f L hL
  rw [residual_discrete_tc_iff]
  exact kpLevel_traceClass_of_residual F 1 m f L hL (hr F f L hL)

end RankTwo
end Langlands.KazhdanPatterson

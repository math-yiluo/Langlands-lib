import Langlands.Automorphic.GeneralLinearFullAEL2CuspidalCompactnessProof
import Langlands.Automorphic.GroupSchemeFullAEL2CuspidalDecompositionProof
import Langlands.Automorphic.GroupSchemeRestrictionCanonicalCuspidalL2
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Analysis.HilbertSumTransport
import Langlands.Representation.Unitary.DiscretePartHilbertSum

/-! # The canonical cuspidal Hilbert decomposition with a chosen summand -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2200
set_option maxHeartbeats 2300000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Automorphic.CanonicalL2

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.Analysis
open Langlands.Automorphic.GroupSchemeFunctions

private theorem irred_comap_subtype {G H : Type} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ G H} {S V : Submodule ℂ H}
    (hS : IsClosed (S : Set H)) (hV : IsIrreducibleSubrepresentation ρ V) (hVS : V ≤ S)
    {σ : Representation ℂ G S} (hσ : ∀ g x, (σ g x : H) = ρ g x) :
    IsIrreducibleSubrepresentation σ (V.comap S.subtype) := by
  let P := V.comap S.subtype
  have hmap : P.map S.subtype = V := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hVS]
  refine ⟨hV.1.preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · intro h
    change P = ⊥ at h
    exact hV.2.1 (hmap.symm.trans (by rw [h, Submodule.map_bot]))
  · intro g x hx
    change (σ g x : H) ∈ V
    rw [hσ]
    exact hV.2.2.1 g _ hx
  · intro W hW hWc hWi
    have hWle : W.map S.subtype ≤ V := hmap ▸ Submodule.map_mono hW
    have hWclosed : IsClosed (W.map S.subtype : Set H) := by
      rw [Submodule.map_coe]
      exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ hWc
    have hWinv (g : G) (x : H) (hx : x ∈ W.map S.subtype) : ρ g x ∈ W.map S.subtype := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨σ g y, hWi g y hy, hσ g y⟩
    have hinj := Submodule.map_injective_of_injective (f := S.subtype) S.subtype_injective
    rcases hV.2.2.2 (W.map S.subtype) hWle hWclosed hWinv with h | h
    · exact Or.inl (hinj (h.trans (Submodule.map_bot _).symm))
    · exact Or.inr (hinj (h.trans hmap.symm))

variable (F : Type) [Field F] [NumberField F] (n : ℕ)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

local instance : IsAffine (GLₙ).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance : Smooth (GLₙ).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive GLₙ)

set_option hygiene false in
local notation "L" => Lp ℂ 2 (canonicalMeasure F GLₙ)
set_option hygiene false in
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F GLₙ centralSplitTorusCharacter hPD hG
set_option hygiene false in
local notation "R" => canonicalL2RightAction F GLₙ centralSplitTorusCharacter hG

local instance : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule F GLₙ centralSplitTorusCharacter hPD hG).completeSpace_coe

/-- The canonical cuspidal subspace is a Hilbert sum of closed irreducibles,
with an arbitrary irreducible cuspidal subspace among the summands. -/
theorem exists_canonicalCuspidalHilbertSum_mem
    (V : Submodule ℂ L) (hV : IsIrreducibleSubrepresentation R V) (hVC : V ≤ Cusp) :
    ∃ (J : Type) (P : J → Submodule ℂ L),
      Function.Injective P ∧ (∀ j, IsIrreducibleSubrepresentation R (P j)) ∧
      (∀ j, P j ≤ Cusp) ∧
      IsHilbertSum ℂ (fun j => Submodule.comap (Cusp).subtype (P j))
        (fun j => (Submodule.comap (Cusp).subtype (P j)).subtypeₗᵢ) ∧ ∃ j, P j = V := by
  let T := canonicalTorus F GLₙ
  let i := canonicalComponent F GLₙ
  let : (characterRestrict i).range.FiniteIndex := canonical_finiteIndex F GLₙ hG
  let := AdelicGroupPoints.normOneHaarRightInvariant F GLₙ hG.smooth hG.connectedSpace
  have hs := isSplitComponent_canonicalComponent F GLₙ
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective F GLₙ centralSplitTorusCharacter hG
  let hc := hs.1.2
  let S := fullAEL2CuspidalSubmodule F GLₙ hPD hG T i hi I e hc
  let σ := fullAEL2CuspidalRightAction F GLₙ hPD hG T i hi I e hc
  let μR := haarQuotientMeasureRightInvariant F GLₙ T i hi I e hc
  let R₀ := quotientL2RightAction F GLₙ T i (positiveRationalQuotientHaarMeasure F GLₙ T i) μR
  let hCc := isClosed_canonicalFullAEL2CuspidalSubmodule F GLₙ centralSplitTorusCharacter hPD hG
  let σc : Representation ℂ (AdelicGroupPoints F GLₙ) Cusp :=
    (canonicalFullAEL2CuspidalSubrepresentation F GLₙ centralSplitTorusCharacter hPD hG).toRepresentation
  have hσc (g : AdelicGroupPoints F GLₙ) (x : Cusp) : (σc g x : L) = R g x := rfl
  let e₀ := canonicalL2Equiv F GLₙ
  have hC : S.map (e₀.toLinearEquiv : _ →ₗ[ℂ] _) = Cusp := by
    ext x
    rw [Submodule.mem_map_equiv, mem_canonicalFullAEL2CuspidalSubmodule_iff F GLₙ]
    rfl
  let eC : S ≃ₗᵢ[ℂ] Cusp := (e₀.submoduleMap S).trans (LinearIsometryEquiv.ofEq _ _ hC)
  have heC (x : S) : (eC x : L) = e₀ (x : Lp ℂ 2 _) := by
    exact LinearIsometryEquiv.coe_ofEq_apply hC _
  have hE (g : AdelicGroupPoints F GLₙ) (x : S) : eC (σ g x) = σc g (eC x) := by
    apply Subtype.ext
    rw [heC, hσc, heC]
    change e₀ (R₀ g x.val) = R g (e₀ x.val)
    exact canonicalL2Equiv_rightAction F GLₙ centralSplitTorusCharacter hG μR g x.val
  obtain ⟨A, hA, hAsum, -⟩ := groupSchemeFullAEL2CuspidalDecomposition F GLₙ hPD hG T i hi I e hc
    (generalLinearFullAEL2CuspidalCompactness F n hPD hG T i hi I e hc)
  let P₀ (j : A) := j.val.map (eC.toLinearEquiv : S →ₗ[ℂ] Cusp)
  have hAi (j : A) : IsIrreducibleSubrepresentation σc (P₀ j) := by
    obtain ⟨hn, hcl, hinv, hirr⟩ := hA j.val j.property
    exact IsIrreducibleSubrepresentation.map_linearIsometryEquiv eC hE ⟨hcl, hn, hinv, hirr⟩
  let : ∀ j : A, CompleteSpace (P₀ j) := fun j => (hAi j).1.completeSpace_coe
  have h₀ := isHilbertSum_map_linearIsometryEquiv eC (fun j : A => j.val)
    (fun j => (hA j.val j.property).2.1) hAsum
  have hdisc : discretePart σc = ⊤ := by
    apply top_unique
    exact (top_le_topologicalClosure_iSup_of_isHilbertSum P₀ h₀).trans
      (Submodule.topologicalClosure_mono (iSup_le fun j => le_sSup (hAi j)))
  have hV' := irred_comap_subtype hCc hV hVC hσc
  have hnorm (g : AdelicGroupPoints F GLₙ) (x : Cusp) : ‖σc g x‖ = ‖x‖ := by
    change ‖(σc g x : L)‖ = ‖(x : L)‖
    rw [hσc, norm_canonicalL2RightAction hG]
  obtain ⟨B, hVmem, hBi, hBo, hB⟩ := exists_orthogonal_irreducible_family_mem σc hnorm hV'
  let P (j : B) := j.val.map (Cusp).subtype
  have hinj : Function.Injective P := fun _ _ h => Subtype.ext
    (Submodule.map_injective_of_injective (f := (Cusp).subtype) (Cusp).subtype_injective h)
  refine ⟨B, P, hinj, fun j => (hBi j.val j.property).map_subtype Cusp hCc hσc,
    fun j x hx => ?_, ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := hx
    exact y.property
  · have hp (j : B) : (P j).comap (Cusp).subtype = j.val :=
      Submodule.comap_map_eq_of_injective (Cusp).subtype_injective _
    let IsSum (Q : B → Submodule ℂ Cusp) : Prop :=
      IsHilbertSum ℂ (fun j => Q j) (fun j => (Q j).subtypeₗᵢ)
    change IsSum (fun j => (P j).comap (Cusp).subtype)
    rw [funext hp]
    have heq : (⨆ j : B, j.val).topologicalClosure = ⊤ := by rw [← sSup_eq_iSup', hB, hdisc]
    let : ∀ j : B, CompleteSpace (j.val : Submodule ℂ Cusp) := fun j =>
      (hBi j.val j.property).1.completeSpace_coe
    exact IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr
      (fun j k hjk => hBo j.property k.property (fun h => hjk (Subtype.ext h)))) heq.ge
  · refine ⟨⟨_, hVmem⟩, ?_⟩
    change (V.comap (Cusp).subtype).map (Cusp).subtype = V
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hVC]

end Langlands.Automorphic.CanonicalL2

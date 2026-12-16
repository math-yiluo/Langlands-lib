import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorBound
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealExteriorTranslationOrders
import Langlands.Representation.RealReductive.VoganSummandComparison
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Descending a two-block isomorphism by one exterior translation -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric LeviTensor Langlands.Automorphic
open Langlands.GroupScheme.GeneralLinear Langlands.Automorphic.ComplexPlaceParameter HighestStep
open private induced_adm from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentCompactBound
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {n : ℕ} {Y Z H H' : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
  {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ}

private theorem transfer_occurrence (h : RealSegmentCharacterSubquotient χ H' Z)
    {e : H'.Space ≃ₗ[ℂ] H.Space} (he : H'.Intertwines H e.toLinearMap) :
    RealSegmentCharacterSubquotient χ H Z := by
  obtain ⟨hn,hχ,W,i,q,hi,hin,hq,hs⟩ := h
  exact ⟨hn,hχ,W,_,q,he.comp hi,e.injective.comp hin,hq,hs⟩

private theorem compare_orders (hy : RealSegmentCharacterSubquotient χ H Y)
    (hz : RealSegmentCharacterSubquotient χ H' Z)
    (hd : IsAdmissibleGKModule Y.groupAction) (hd' : IsAdmissibleGKModule Z.groupAction)
    (u : Y.Space ≃ₗ[ℂ] Z.Space) (hu : ∀ k x, u (Y.groupAction k x) = Z.groupAction k (u x))
    (e : H'.Space ≃ₗ[ℂ] H.Space) (he : H'.Intertwines H e.toLinearMap)
    (h : RealSegmentCompactBound χ H Y ∨ RealSegmentCompactBound χ H' Z) :
    ∃ T : Z.Space →ₗ[ℂ] Y.Space, Z.Intertwines Y T ∧ Function.Bijective T := by
  rcases h with h|h
  · exact realSegmentCompactBound_swap h hy (transfer_occurrence hz he) hd hd' u.toLinearMap hu u.injective
  · have hv (k y) : u.symm (Z.groupAction k y) = Y.groupAction k (u.symm y) := by
      apply u.injective
      rw [hu,u.apply_symm_apply,u.apply_symm_apply]
    obtain ⟨t,ht,hb⟩ := realSegmentCompactBound_swap h hz (transfer_occurrence hy he.inv)
      hd' hd u.symm.toLinearMap hv u.symm.injective
    let f := LinearEquiv.ofBijective t hb
    have hf : Y.Intertwines Z f.toLinearMap := ht
    exact ⟨f.symm.toLinearMap,hf.inv,f.symm.bijective⟩
end

variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s x : Fin B.length → ℂ)
  (p : ℕ) (c : ℂ) (lam : Fin N → ℂ)
local notation "F" => shiftedWedgePair N p c
local notation "χ" => dualExteriorCharacter lam

/-- Block conditions for translating the block with label `i`, independently of
which label comes first. -/
def DualExteriorSwapData (i j : Fin B.length) : Prop :=
  (B.size i : ℂ) * c = p ∧ s i = x i ∧ x j - s j = c ∧ π j = J j ∧
  ∃ a : Fin (B.size i) → ℂ, RealSegmentCentralProjection (dualExteriorCharacter a)
    (realBlockPairModule (J i)) (dualExteriorTensor (π i) p c) ∧
    DualExteriorFirstIsolation π s p c i j a lam
#check DualExteriorSwapData

private theorem compare_input {i j : Fin B.length} (hB : B.length = 2) (hij : i ≠ j)
    (h : DualExteriorSwapData π J s x p c lam i j) (hn : Nontrivial (inducedKFinite J x))
    (hχ : HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J x).lieAction χ) :
    RealSegmentCharacterSubquotient χ (realInducedTensorModule π s F) (realInducedPairModule J x) ∧
    (i < j → RealSegmentCompactBound χ (realInducedTensorModule π s F) (realInducedPairModule J x)) := by
  obtain ⟨hp,hi,hj,he,a,hπ,hsep⟩ := h
  exact ⟨⟨hn,hχ,realDualExteriorOccurrence π J s x p c a hB hij hi hj he hπ⟩,
    fun hlt => realDualExteriorBound π J s x p c a lam hB hlt hp he hπ hsep⟩

variable (σ : Equiv.Perm (Fin B.length))
local notation "P" => permutedBlocks (B := B) σ π
local notation "Q" => permutedBlocks (B := B) σ J
local notation "s'" => permutedParameter (B := B) σ s
local notation "x'" => permutedParameter (B := B) σ x

private theorem permute_data (i j : Fin B.length) (h : DualExteriorSwapData π J s x p c lam i j) :
    DualExteriorSwapData (B := permutedShape B σ) P Q s' x' p c lam (σ i) (σ j) := by
  change DualExteriorSwapData π J s x p c lam (σ.symm (σ i)) (σ.symm (σ j))
  simpa only [Equiv.symm_apply_apply] using h

/-- An isomorphism before translation gives one after translation if the
desired inductions are nonzero with the specified common character and the
translated block occurs first in at least one of the orders. -/
def RealDualExteriorSwap (i j : Fin B.length) : Prop :=
  B.length = 2 → (i < j ∨ σ i < σ j) → (∀ a, (J a).IsIrreducibleAdmissible) →
  Nontrivial (inducedKFinite J x) → Nontrivial (inducedKFinite Q x') →
  HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J x).lieAction χ →
  HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule Q x').lieAction χ →
  DualExteriorSwapData π J s x p c lam i j →
  (∃ f : InducedMap P s' π s, Function.Bijective f.val) →
  ∃ T : InducedMap Q x' J x, Function.Bijective T.val

#check RealDualExteriorSwap

theorem realDualExteriorSwap (i j : Fin B.length) : RealDualExteriorSwap π J s x p c lam σ i j := by
  rintro hB hord hJ hn hn' hχ hχ' h ⟨f,hf⟩
  have hij : i ≠ j := by rintro rfl; simp at hord
  obtain ⟨hy,byOrder⟩ := compare_input π J s x p c lam hB hij h hn hχ
  obtain ⟨hz,byPerm⟩ := compare_input P Q s' x' p c lam hB (σ.injective.ne hij)
    (permute_data π J s x p c lam σ i j h) hn' hχ'
  obtain ⟨u,hu⟩ := realInducedCompactPermutation N B J hJ σ x x'
  have hk (k v) := LinearMap.congr_fun (u.isIntertwining' k) v
  let e := LinearEquiv.ofBijective (f.val.rTensor (F).Space)
    ⟨Module.Flat.rTensor_preserves_injective_linearMap f.val hf.1,LinearMap.rTensor_surjective _ hf.2⟩
  have he : (realInducedTensorModule P s' F).Intertwines (realInducedTensorModule π s F) e.toLinearMap :=
    ModuleRep.tensorProduct_intertwines ((realInducedPairModule_intertwines P s' π s f.val).mpr f.property)
  obtain ⟨T,hT,hbij⟩ := compare_orders hy hz (induced_adm B J x hJ)
    (induced_adm _ Q x' (fun a => hJ (σ⁻¹ a))) (LinearEquiv.ofBijective u.toLinearMap hu)
    (fun k v => hk (toUnitaryMatrix (glReal N) (glReal_mem_maximalCompact_iff N) k) v)
    e he (hord.imp byOrder byPerm)
  exact ⟨⟨T,(realInducedPairModule_intertwines Q x' J x T).mp hT⟩,hbij⟩

end Langlands.NormalizedIntertwining.Archimedean

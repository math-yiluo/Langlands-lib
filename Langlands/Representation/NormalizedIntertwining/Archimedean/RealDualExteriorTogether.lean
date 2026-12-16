import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorJoint

/-! # Descending a swap by simultaneous exterior translation -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.SingleTranslation
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic
open Langlands.LocalFactor.Archimedean Langlands.Archimedean.Kostant HighestStep
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open Langlands.Classification.SegmentProductCuspidalEmbedding
open private realCenteredPair_nontrivial from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap
open private support_list from Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiagonalOneBlockImage
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem projection_bound {n : ℕ} {Y H : ModuleRep.{0,0,0} (glReal n).harishChandraPair}
    {χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ} (h : RealSegmentCentralProjection χ Y H) :
    RealSegmentCompactBound χ H Y := by
  obtain ⟨z,a,b,hz,_,hb,_,hab,_⟩ := h
  refine ⟨z,b,hz,hb.1,?_⟩
  rw [← hab]
  intro x hx
  simp only [LinearMap.mem_ker,LinearMap.comp_apply] at hx ⊢
  rw [hx,map_zero]

section
variable {N : ℕ} {B : BlockShape N} (π J : Blocks ℝ B) (s : Fin B.length → ℂ)
  (σ : Equiv.Perm (Fin B.length))
local notation "P" => permutedBlocks (B := B) σ π
local notation "Q" => permutedBlocks (B := B) σ J
local notation "s'" => permutedParameter (B := B) σ s

private theorem two_orders (p q : ℕ) (c : ℂ) (lam : Fin N → ℂ)
    {i j : Fin B.length} (a : Fin (B.size i) → ℂ) (b : Fin (B.size j) → ℂ)
    (hB : B.length = 2) (hij : i < j) (hji : σ j < σ i)
    (hp : (B.size i : ℂ) * c = p) (hq : (B.size j : ℂ) * c = q)
    (hJ : ∀ l, (J l).IsIrreducibleAdmissible) (hn : Nontrivial (inducedKFinite J s))
    (hχ : HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule J s).lieAction
      (dualExteriorCharacter lam))
    (hχ' : HasSpecifiedInfinitesimalCharacter (glReal N) (realInducedPairModule Q s').lieAction
      (dualExteriorCharacter lam))
    (hi : RealSegmentCentralProjection (dualExteriorCharacter a) (realBlockPairModule (J i))
      (dualExteriorTensor (π i) p c))
    (hj : RealSegmentCentralProjection (dualExteriorCharacter b) (realBlockPairModule (J j))
      (dualExteriorTensor (π j) q c))
    (hsep : DualExteriorIsolation π s p q c i j a b lam)
    (hf : ∃ f : InducedMap P s' π s, Function.Injective f.val) :
    ∃ T : InducedMap Q s' J s, Function.Bijective T.val := by
  have hc := realDualExteriorProjection π J s p q c a b lam hB hij hp hJ hn hχ hi hj hsep
  have ei := realBlockTensorEmbedding_of_projection _ _ _ hi
  have ej := realBlockTensorEmbedding_of_projection _ _ _ hj
  refine realSegmentCompactBound N B J hJ σ s s' _ _ (projection_bound hc)
    ⟨hn,hχ,realDualExteriorLevi π J s p q c hB hij hp ei ej⟩ ?_
  obtain ⟨u,hu⟩ := realInducedCompactPermutation N B J hJ σ s s'
  refine ⟨Function.Injective.nontrivial hu.1,hχ',?_⟩
  have hrev : (realInducedPairModule Q s').OccursAsSubquotient
      (realInducedTensorModule P s' (shiftedWedgePair N (p+q) c)) := by
    rw [Nat.add_comm p q]
    refine realDualExteriorLevi (B := permutedShape B σ) P Q s' q p c hB hji ?_ ?_ ?_
    · change (B.size (σ.symm (σ j)) : ℂ) * c = q
      rw [Equiv.symm_apply_apply]; exact hq
    · change RealBlockTensorEmbedding (π (σ.symm (σ j))) (J (σ.symm (σ j))) (shiftedWedgePair _ q c)
      rw [Equiv.symm_apply_apply]; exact ej
    · change RealBlockTensorEmbedding (π (σ.symm (σ i))) (J (σ.symm (σ i))) (shiftedWedgePair _ p c)
      rw [Equiv.symm_apply_apply]; exact ei
  obtain ⟨f,hf⟩ := hf
  obtain ⟨Z,g,r,hg,hgi,hr,hrs⟩ := hrev
  let F := shiftedWedgePair N (p+q) c
  have ht : (realInducedTensorModule P s' F).Intertwines (realInducedTensorModule π s F)
      (f.val.rTensor F.Space) := ModuleRep.tensorProduct_intertwines
        ((realInducedPairModule_intertwines P s' π s f.val).mpr f.property)
  exact ⟨Z,_,r,ht.comp hg,(Module.Flat.rTensor_preserves_injective_linearMap f.val hf).comp hgi,hr,hrs⟩
end

variable (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
  (π J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ) (d : Fin 2 → ComplexCharacterData)
local notation "C" => segmentBlockShape n k

/-- Simultaneous descent when the upper real part of the first segment lies
between the two real parts of the singleton. -/
def RealDualExteriorTogether : Prop :=
  (∀ i, (δ i).IsIrreducibleAdmissible) → (∀ i, IsRealLanglandsParameter (δ i) [.induced (d i)]) →
  (∀ i, IsRealUnitaryDiscreteBlock (.induced (d i))) →
  (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ)/2)) →
  k 1 = 0 → (∀ i : Fin 2, ExteriorStepEntry (k i) (d i) (J i) (π i)) →
  (x 0).re + k 0/2 + (d 0).weight/2 ≤ (x 1).re + (d 1).weight/2 →
  (x 1).re - (d 1).weight/2 ≤ (x 0).re + k 0/2 + (d 0).weight/2 →
  (∃ f : InducedMap (permutedBlocks (B := C) swapBlocks π) (permutedParameter (B := C) swapBlocks x)
    π x, Function.Injective f.val) →
  ∃ T : InducedMap (permutedBlocks (B := C) swapBlocks J) (permutedParameter (B := C) swapBlocks x)
    J x, Function.Bijective T.val

#check RealDualExteriorTogether

theorem realDualExteriorTogether : RealDualExteriorTogether n k δ π J x d := by
  intro hδ hd hu hJ hk hstep htop hbot hf
  let D : Fin 2 → RealBlock := fun i => .induced (d i)
  have hdis (l : Fin 2) : (δ l).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ l) t :=
    ⟨hδ l,realDiscreteParameter (D l),D l,hd l,hu l,rfl⟩
  obtain ⟨lam,hl⟩ := support_list _ (length_realSegmentExponentSupport n k δ x D hd)
  have h₀ := hstep 0
  have h₁ := hstep 1
  rw [hk] at h₁
  refine two_orders (B := C) π J x swapBlocks (k 0+1) 1 (1/2) lam (i := (0 : Fin 2)) (j := (1 : Fin 2))
    (centeredPairParameter _ (k 0) (d 0)) (centeredPairParameter _ 0 (d 1)) rfl (show (0 : Fin 2) < 1 by decide)
    (show swapBlocks 1 < swapBlocks 0 by decide)
    ?_ ?_ (fun i => (hJ i).1) (realCenteredPair_nontrivial n k δ J x hdis hJ)
    (realCenteredSegmentCharacter n k δ J x D hdis hd hJ (Equiv.refl _) (fun _ => rfl) lam hl)
    (realSegmentSupportCharacter n k δ J x D hdis hd hJ swapBlocks (Equiv.refl _) (fun _ => rfl) lam hl)
    h₀.2.2.2 h₁.2.2.2 (realDualExteriorJoint J π x _ _ _ _ lam (hu 0) (hu 1) h₀ h₁ htop hbot ?_) hf
  · rw [← h₀.1]; push_cast; ring
  · rw [← h₁.1]; norm_num
  · rw [← Multiset.coe_eq_coe.mpr hl,realSegmentExponentSupport_sum k x D hu,Fin.sum_univ_two,hk]

end Langlands.NormalizedIntertwining.Archimedean.SingleTranslation

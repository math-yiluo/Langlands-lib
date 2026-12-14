import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageProof
import Langlands.Representation.RealReductive.Vogan.CochainNullHomotopy

/-! # The simple head of a quotient of a decreasing real induction -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {X Y L : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

private theorem proper_preimage (q : X.Space →ₗ[ℂ] Y.Space) (hq : X.Intertwines Y q)
    (hs : Function.Surjective q) (U : Submodule ℂ Y.Space)
    (hk : ∀ k y, y ∈ U → Y.groupAction k y ∈ U) (hl : ∀ a y, y ∈ U → Y.lieAction a y ∈ U)
    (hne : U ≠ ⊤) : IsGKSubmodule X.groupAction X.lieAction (U.comap q) ∧ U.comap q ≠ ⊤ := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k x hx
    rw [Submodule.mem_comap,hq.1]
    exact hk k _ hx
  · intro a x hx
    rw [Submodule.mem_comap,hq.2]
    exact hl a _ hx
  · intro h
    apply hne
    rw [← Submodule.map_comap_eq_of_surjective hs U,h,Submodule.map_top,LinearMap.range_eq_top.mpr hs]

theorem RealSegmentHeadMap.simple {π : X.Space →ₗ[ℂ] L.Space}
    (h : RealSegmentHeadMap (Y := X) (L := L) π) (hne : Nontrivial L.Space) :
    IsIrreducibleGKModule L.groupAction L.lieAction := by
  refine ⟨hne,fun U hk hl => ?_⟩
  by_cases ht : U = ⊤
  · exact Or.inr ht
  obtain ⟨hu,hne'⟩ := proper_preimage π h.1 h.2.1 U hk hl ht
  left
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨v,rfl⟩ := h.2.1 x
  exact h.2.2 _ hu.1 hu.2 hne' hx

theorem RealSegmentHeadMap.descend {π : X.Space →ₗ[ℂ] L.Space}
    (h : RealSegmentHeadMap (Y := X) (L := L) π)
    (q : X.Space →ₗ[ℂ] Y.Space) (hq : X.Intertwines Y q) (hs : Function.Surjective q)
    (hne : Nontrivial Y.Space) :
    ∃ T : Y.Space →ₗ[ℂ] L.Space, RealSegmentHeadMap (Y := Y) (L := L) T ∧ T.comp q = π := by
  obtain ⟨hk,hp⟩ := proper_preimage q hq hs ⊥
    (fun k y hy => by rw [show y = 0 from hy,map_zero]; exact Submodule.zero_mem _)
    (fun a y hy => by rw [show y = 0 from hy,map_zero]; exact Submodule.zero_mem _) bot_ne_top
  have hker : LinearMap.ker q ≤ LinearMap.ker π := h.2.2 _ hk.1 hk.2 hp
  obtain ⟨s,hsec⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let T := π.comp s
  have ht (x : X.Space) : T (q x) = π x := by
    change π (s (q x)) = π x
    rw [← sub_eq_zero,← map_sub]
    apply hker
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact LinearMap.congr_fun hsec _
  refine ⟨T,⟨⟨?_,?_⟩,?_,?_⟩,LinearMap.ext ht⟩
  · intro k y
    obtain ⟨x,rfl⟩ := hs y
    exact (congrArg T (hq.1 k x).symm).trans ((ht _).trans ((h.1.1 k x).trans (congrArg _ (ht x).symm)))
  · intro a y
    obtain ⟨x,rfl⟩ := hs y
    exact (congrArg T (hq.2 a x).symm).trans ((ht _).trans ((h.1.2 a x).trans (congrArg _ (ht x).symm)))
  · intro l
    obtain ⟨x,rfl⟩ := h.2.1 l
    exact ⟨q x,ht _⟩
  · intro U hK hL hU y hy
    obtain ⟨hu,hn⟩ := proper_preimage q hq hs U hK hL hU
    obtain ⟨x,rfl⟩ := hs y
    rw [LinearMap.mem_ker,ht]
    exact h.2.2 _ hu.1 hu.2 hn hy

variable {B : BlockShape n} {δ : Blocks ℝ B} {s : Fin B.length → ℂ}

/-- The actual image of the reversal, with restricted pair actions. -/
abbrev realReversalImage (T : InducedMap δ s (permutedBlocks Fin.revPerm δ)
    (permutedParameter Fin.revPerm s)) :=
  ModuleRep.rangeModule ((realInducedPairModule_intertwines _ _ _ _ _).mpr T.property)

private theorem submodule_of_realPair (U : Submodule ℂ (inducedKFinite δ s))
    (hk : ∀ k y, y ∈ U → (realInducedPairModule δ s).groupAction k y ∈ U)
    (hl : ∀ a y, y ∈ U → (realInducedPairModule δ s).lieAction a y ∈ U) :
    IsGKSubmodule (inducedRep δ s) (inducedLie δ s) U := by
  constructor
  · intro k y hy
    rw [← toUnitaryMatrix_unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n) k]
    exact hk _ y hy
  · intro a y hy
    induction a using TensorProduct.inductionOn with
    | tmul z x =>
      have hx : x ∈ (glReal n).lieAlgebra := by rw [(generalLinearStructure n).1.2.2.2]; trivial
      exact hl (z ⊗ₜ[ℝ] (⟨x,hx⟩ : (glReal n).lieAlgebra)) y hy
    | add x y' hx hy' => rw [map_add,LinearMap.add_apply]; exact U.add_mem hx hy'

theorem realReversalImage_head (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧
    ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) (hs : Antitone fun j => (s j).re)
    {T : InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)}
    (ht : IsNormalizedValue realParameterSystem 1 Fin.revPerm δ s T) :
    Nontrivial (realReversalImage T).Space ∧ RealSegmentHeadMap (Y := realInducedPairModule δ s)
      (L := realReversalImage T) T.val.rangeRestrict := by
  obtain ⟨_,hne,hmax⟩ := (langlandsQuotientImage.1 1 n B δ hδ s hs).2 T ht
  have hi := (realInducedPairModule_intertwines _ _ _ _ _).mpr T.property
  refine ⟨?_,⟨fun k x => Subtype.ext (hi.1 k x),fun a x => Subtype.ext (hi.2 a x)⟩,
    (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩),?_⟩
  · by_contra! h
    apply hne
    apply eq_top_iff.mpr
    intro x _
    exact congrArg Subtype.val (Subsingleton.elim (T.val.rangeRestrict x) 0)
  · intro U hk hl hu x hx
    exact Subtype.ext (LinearMap.mem_ker.mp (hmax _ (submodule_of_realPair U hk hl) hu hx))

/-- The nonzero image of the normalized reversing map is the simple head of
any nonzero quotient of a decreasing induction of real discrete series. -/
theorem realDecreasingQuotientHead (hδ : ∀ i, (δ i).IsIrreducibleAdmissible ∧
    ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) (hs : Antitone fun j => (s j).re)
    (q : inducedKFinite δ s →ₗ[ℂ] Y.Space) (hq : (realInducedPairModule δ s).Intertwines Y q)
    (hsur : Function.Surjective q) (hne : Nontrivial Y.Space) :
    ∃ T : InducedMap δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s),
      IsNormalizedValue realParameterSystem 1 Fin.revPerm δ s T ∧
      IsIrreducibleGKModule (realReversalImage T).groupAction (realReversalImage T).lieAction ∧
      ∃ π : Y.Space →ₗ[ℂ] (realReversalImage T).Space,
        RealSegmentHeadMap (Y := Y) (L := realReversalImage T) π ∧ π.comp q = T.val.rangeRestrict := by
  obtain ⟨P,hP,hreg⟩ := (langlandsQuotientImage.1 1 n B δ hδ s hs).1
  have ht : IsNormalizedValue realParameterSystem 1 Fin.revPerm δ s (P.value s) := ⟨P,hP,hreg,rfl⟩
  obtain ⟨hnz,hπ⟩ := realReversalImage_head hδ hs ht
  exact ⟨P.value s,ht,hπ.simple hnz,hπ.descend q hq hsur hne⟩

open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)
open private upperEndpoint swapPair swappedDiscreteBlocks swappedSegmentQuotients
  singletonFirst_antitone segmentConcatenationQuotient from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private realCenteredPair_nontrivial from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealCenteredPairOffLatticeSwap

def RealSegmentHasHead (Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair) : Prop :=
  ∃ (L : ModuleRep.{0,0,0} (glReal n).harishChandraPair) (π : Y.Space →ₗ[ℂ] L.Space),
    IsIrreducibleGKModule L.groupAction L.lieAction ∧ RealSegmentHeadMap (Y := Y) (L := L) π

private theorem transport_head {m : ℕ} {C : BlockShape m} {τ : Blocks ℝ C} {t : Fin C.length → ℂ}
    (hn : n = m) (hb : HEq B C) (hδ : HEq δ τ) (hs : HEq s t)
    (h : RealSegmentHasHead (realInducedPairModule δ s)) :
    RealSegmentHasHead (realInducedPairModule τ t) := by
  subst m
  cases eq_of_heq hb
  cases eq_of_heq hδ
  cases eq_of_heq hs
  exact h

/-- Putting the upper singleton first gives a product with simple head. -/
def RealDecreasingSegmentHeadStatement : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1))
    (J : Blocks ℝ (segmentBlockShape n k)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (k i) (n i).succ_pos rfl (-(k i : ℝ) / 2)) →
    k 1 = 0 → upperEndpoint k x 0 ≤ upperEndpoint k x 1 →
    RealSegmentHasHead (realInducedPairModule (permutedBlocks (B := segmentBlockShape n k) swapBlocks J)
        (permutedParameter (B := segmentBlockShape n k) swapBlocks x))

set_option maxHeartbeats 4400000 in
theorem realDecreasingSegmentHead : RealDecreasingSegmentHeadStatement := by
  intro n k δ J x hδ hJ hk hx
  let n' := swapPair n
  let k' := swapPair k
  let δ' := swappedDiscreteBlocks δ
  let J' := swappedSegmentQuotients J
  let x' := swapPair x
  let C := segmentBlockShape n k
  have hδ' (i : Fin 2) := hδ (swapBlocks⁻¹ i)
  have hJ' (i : Fin 2) := hJ (swapBlocks⁻¹ i)
  obtain ⟨hN,hC,hCoeffs,hParams⟩ := inducingData_heq_of_labels (F := ℝ)
    (π := J') (s := x') (π' := permutedBlocks (B := C) swapBlocks J)
    (s' := permutedParameter (B := C) swapBlocks x)
    (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => rfl)
  apply transport_head hN hC hCoeffs hParams
  have hnz := realCenteredPair_nontrivial n' k' δ' J' x' hδ' hJ'
  obtain ⟨Q,hQ⟩ := segmentConcatenationQuotient refinementSurjections.1.1 n' k' δ' J' x'
    (fun i => (hδ' i).1.2) hJ'
  have hs := singletonFirst_antitone k' x' hk hx
  obtain ⟨T,_,hirr,π,hπ,_⟩ := realDecreasingQuotientHead (B := segmentShape n' k')
    (δ := segmentBlocks k' δ') (s := segmentParameter k' x') (Y := realInducedPairModule J' x')
    (fun i => hδ' ((segmentPosition k').symm i).1) hs Q.val
    ((realInducedPairModule_intertwines _ _ _ _ _).mpr Q.property) hQ hnz
  exact ⟨realReversalImage T,π,hirr,hπ⟩

#check RealDecreasingSegmentHeadStatement
end Langlands.NormalizedIntertwining.Archimedean

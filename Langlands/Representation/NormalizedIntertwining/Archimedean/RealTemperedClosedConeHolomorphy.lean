import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

/-!
# Real tempered holomorphy on the closed inversion cone

A real tempered block has an irreducible standard model with zero real exponents.
The normalized presentations for its discrete-series refinement pull back to the
standard models and then transport to the actual inducing blocks.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isIrreducibleAdmissible_realTemperedStandardBlock {n : ℕ} {ds : List RealBlock}
    (hr : realRank ds = n) (ht : ∀ x ∈ ds, realBlockExponent x = 0) :
    (realStandardBlock n ds).IsIrreducibleAdmissible :=
  ⟨realTemperedStandardIrreducible n ds hr (fun x hx y hy => (ht x hx).trans (ht y hy).symm),
    realStandardAdmissible n ds⟩

private theorem isRealLanglandsParameter_ownTemperedStandardBlock {n : ℕ} {ds : List RealBlock}
    (hr : realRank ds = n) (ht : ∀ x ∈ ds, realBlockExponent x = 0)
    (hp : ∀ d : ComplexCharacterData, RealBlock.induced d ∈ ds → 0 < d.weight) :
    IsRealLanglandsParameter (realStandardBlock n ds) ds := by
  have hirr := (isIrreducibleAdmissible_realTemperedStandardBlock hr ht).1
  let _ : Nontrivial (realStandardBlock n ds).KFinite := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : (realStandardBlock n ds).KFinite)
  refine ⟨hr, List.pairwise_of_forall_mem_list ?_, hp, LinearMap.id,
    fun h => hv (LinearMap.congr_fun h v), ?_⟩
  · intro x hx y hy
    rw [ht x hx, ht y hy]
  · exact isRealStandardIntertwiner_of_mem
      (HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

/-- The nonzero defining intertwiner of a tempered real parameter is a linear equivalence
from the standard model to the given irreducible admissible block. -/
theorem exists_realTemperedStandardBlockEquiv {n : ℕ} {π : Block ℝ n} {ds : List RealBlock}
    (hπ : π.IsIrreducibleAdmissible) (hd : IsRealLanglandsParameter π ds)
    (ht : ∀ x ∈ ds, realBlockExponent x = 0) :
    ∃ E : (realStandardBlock n ds).KFinite ≃ₗ[ℂ] π.KFinite,
      E.toLinearMap ∈ HarishChandraPair.coefficientIntertwiners (realStandardBlock n ds).gkRep
        (realStandardBlock n ds).gkLie π.gkRep π.gkLie := by
  obtain ⟨hr, -, -, A, hA₀, hA⟩ := hd
  have hirr := (isIrreducibleAdmissible_realTemperedStandardBlock hr ht).1
  have hker := hA.isGKSubmodule_ker
  have hAi : Function.Injective A := by
    rcases hirr.2 _ hker.1 hker.2 with hbot | htop
    · exact LinearMap.ker_eq_bot.1 hbot
    · exact (hA₀ (LinearMap.ker_eq_top.1 htop)).elim
  refine ⟨LinearEquiv.ofBijective A ⟨hAi, hA.surjective hπ.1 hA₀⟩, ?_⟩
  exact HarishChandraPair.mem_coefficientIntertwiners.mpr
    ⟨hA.map_realStandardRep, hA.map_realStandardLie⟩

variable {N : ℕ} {B : BlockShape N}

/-- A regular normalized value for the discrete refinement of a real tempered standard list
gives a value on the original list by identifying the induced function spaces. -/
theorem realStandardList_normalizedValue_of_refinement (a : ℝˣ) (C : BlockRefinement B)
    (x : ∀ i, Fin (C i).length → RealBlock)
    (hx : ∀ i j, (x i j).rank = (C i).size j)
    (ht : ∀ i j, realBlockExponent (x i j) = 0)
    (hp : ∀ i j d, x i j = RealBlock.induced d → 0 < d.weight)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    let D := B.flatten C
    let y := flattenBlockEntries B C x
    let δ := realStandardSingletonBlocks D y
    let τ := refinedPermutation B C σ
    let t := refinedParameter B C (fun _ _ => 0) s
    let he := realStandard_refinementCarrierEqualities B C x hx σ
    ∀ A, IsNormalizedValue realParameterSystem a τ δ t A →
      IsNormalizedValue realParameterSystem a σ (realStandardListBlocks B (fun i => List.ofFn (x i)))
        s (A.of_equal_carriers (he s).1 (he s).2) := by
  intro D y δ τ t he A hval
  let e := B.flattenBlockEquiv C
  let ds₀ := realRefinedListParameters B C x
  have hy (k : Fin D.length) : (y k).rank = D.size k := hx (e.symm k).1 (e.symm k).2
  have hypos (k : Fin D.length) (d) (hd : y k = RealBlock.induced d) : 0 < d.weight :=
    hp (e.symm k).1 (e.symm k).2 d hd
  have hytemp (k : Fin D.length) : realBlockExponent (y k) = 0 := ht (e.symm k).1 (e.symm k).2
  have hδ (k : Fin D.length) : (δ k).IsIrreducibleAdmissible := by
    change (realStandardBlock (D.size k) [y k]).IsIrreducibleAdmissible
    rw [← hy k]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (y k)
  have hpar (k : Fin D.length) : IsRealLanglandsParameter (δ k) [y k] := by
    change IsRealLanglandsParameter (realStandardBlock (D.size k) [y k]) [y k]
    rw [← hy k]
    exact isRealLanglandsParameter_realStandardBlock_singleton (y k) (hypos k)
  exact hval.of_equal_carrier_refinement realParameterSystem a he (fun k => (hδ k).2) (by
    intro ds hds
    have hds₀ : ds = ds₀ := by
      funext k
      exact List.perm_singleton.mp ((realLanglandsParameter_perm_of_tempered (hδ k) (hpar k)
        (hds k) (by
          intro z hz
          obtain rfl := List.mem_singleton.mp hz
          exact hytemp k)).symm)
    subst ds
    refine ⟨fun i => List.ofFn (x i), ?_, fun u =>
      ⟨normalizingNumerator_realStandardRefinement B C σ x u,
        normalizingDenominator_realStandardRefinement B C σ x u a⟩⟩
    intro i
    apply isRealLanglandsParameter_ownTemperedStandardBlock
    · rw [RealCartanBlockLayout.realRank_ofFn, show (fun j => (x i j).rank) = (C i).size from funext (hx i),
        (C i).sum_eq]
    · intro z hz
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
      exact ht i j
    · intro d hd
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hd
      exact hp i j d hj)

private theorem realStandardList_holomorphicAt (a : ℝˣ) (C : BlockRefinement B)
    (x : ∀ i, Fin (C i).length → RealBlock)
    (hx : ∀ i j, (x i j).rank = (C i).size j)
    (ht : ∀ i j, realBlockExponent (x i j) = 0)
    (hp : ∀ i j d, x i j = RealBlock.induced d → 0 < d.weight)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt realParameterSystem a σ
      (realStandardListBlocks B (fun i => List.ofFn (x i))) s := by
  let D := B.flatten C
  let e := B.flattenBlockEquiv C
  let y := flattenBlockEntries B C x
  let δ := realStandardSingletonBlocks D y
  let τ := refinedPermutation B C σ
  let t := refinedParameter B C (fun _ _ => 0) s
  have hy (k : Fin D.length) : (y k).rank = D.size k := hx (e.symm k).1 (e.symm k).2
  have hδ (k : Fin D.length) : (δ k).IsIrreducibleAdmissible := by
    change (realStandardBlock (D.size k) [y k]).IsIrreducibleAdmissible
    rw [← hy k]
    exact isIrreducibleAdmissible_realStandardBlock_singleton (y k)
  have hpar (k : Fin D.length) : IsRealLanglandsParameter (δ k) [y k] := by
    change IsRealLanglandsParameter (realStandardBlock (D.size k) [y k]) [y k]
    rw [← hy k]
    exact isRealLanglandsParameter_realStandardBlock_singleton (y k) (hp (e.symm k).1 (e.symm k).2)
  have hdisc (k : Fin D.length) : realParameterSystem.IsDiscrete (y k) := by
    refine ⟨ht (e.symm k).1 (e.symm k).2, ?_⟩
    split
    · trivial
    · exact hp (e.symm k).1 (e.symm k).2 _ (by assumption)
  have htcone : ∀ kl ∈ permutationInversions D.length τ, 0 ≤ (t kl.1 - t kl.2).re := by
    intro kl hkl
    have hc := (mem_refinedPermutationInversions_iff B C σ (e.symm kl.1) (e.symm kl.2)).mp (by
      change (e (e.symm kl.1), e (e.symm kl.2)) ∈ _
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hkl)
    simpa only [t, refinedParameter, Complex.ofReal_zero, add_zero, e] using hs _ hc
  obtain ⟨P, HP, hPt⟩ := realDiscreteSeriesClosedConeHolomorphy a N D δ
    (fun k => ⟨hδ k, _, y k, hpar k, hdisc k, rfl⟩) 1 τ t htcone
  have hval : IsNormalizedValue realParameterSystem a τ δ t (P.value t) := ⟨P, HP, hPt, rfl⟩
  obtain ⟨Q, hQ, hQs, -⟩ := realStandardList_normalizedValue_of_refinement a C x hx ht hp σ s _ hval
  exact ⟨Q, hQ, hQs⟩

/-- Holomorphy of the real normalized operator for all tempered inducing blocks and all
permutations on the closed inversion cone. -/
def RealTemperedClosedConeHolomorphy : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℝ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock realParameterSystem (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
      IsNormalizedHolomorphicAt realParameterSystem a σ π s

/-- Induction in stages in scalar standard models and blockwise transport give closed-cone
holomorphy for real tempered inducing data. -/
theorem realTemperedClosedConeHolomorphy : RealTemperedClosedConeHolomorphy := by
  intro a N B π hπ σ s hs
  choose ds hds ht using fun i => (hπ i).2
  let x (i : Fin B.length) : Fin (ds i).length → RealBlock := (ds i).get
  have hlist (i : Fin B.length) : List.ofFn (x i) = ds i := List.ofFn_get _
  let C : BlockRefinement B := fun i =>
    { length := (ds i).length
      size := fun j => (x i j).rank
      positive := RealCartanBlockLayout.blockSizes_pos (x i)
      sum_eq := by rw [← RealCartanBlockLayout.realRank_ofFn, hlist]; exact (hds i).1 }
  let δ := realStandardListBlocks B ds
  have hx (i : Fin B.length) (j : Fin (C i).length) : (x i j).rank = (C i).size j := rfl
  have hxt (i : Fin B.length) (j : Fin (C i).length) : realBlockExponent (x i j) = 0 :=
    ht i _ (List.get_mem _ _)
  have hxp (i : Fin B.length) (j : Fin (C i).length) (d) (hd : x i j = RealBlock.induced d) :
      0 < d.weight := (hds i).2.2.1 d (hd ▸ List.get_mem (ds i) j)
  have hcanon := realStandardList_holomorphicAt a C x hx hxt hxp σ s hs
  simp only [hlist] at hcanon
  have hδ (i : Fin B.length) : (δ i).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_realTemperedStandardBlock (hds i).1 (ht i)
  choose E hE using fun i => exists_realTemperedStandardBlockEquiv (hπ i).1 (hds i) (ht i)
  exact realNormalizedHolomorphyTransfer realUnnormalizedPresentationExistence a N B δ π hδ
    (fun i => (hπ i).1) E (fun i => (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).1)
    (fun i X => (HarishChandraPair.mem_coefficientIntertwiners.mp (hE i)).2 (1 ⊗ₜ X)) σ s hcanon

end Langlands.NormalizedIntertwining.Archimedean

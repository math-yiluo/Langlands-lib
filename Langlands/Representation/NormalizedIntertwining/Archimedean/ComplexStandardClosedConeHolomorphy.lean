import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexStandardListCarrier
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

/-!
# Closed-cone holomorphy for complex tempered standard blocks

The refined character-block presentations have the same normalizing factors as the
coarse principal-series blocks. Pulling back regular presentations gives the
holomorphy assertion for complex standard models with unitary character entries.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open LeviTensor

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem complexPairBlocks_list_prod {m n : ℕ} {M : Type*} [CommMonoid M]
    (x : Fin m → ComplexCharacterData) (y : Fin n → ComplexCharacterData)
    (f : ComplexCharacterData → M) :
    ((complexPairBlocks (List.ofFn x) (List.ofFn y)).map f).prod =
      ∏ i : Fin m, ∏ j : Fin n, f ((x i).mul (y j)) := by
  have h (xs : List ComplexCharacterData) :
      ((complexPairBlocks xs (List.ofFn y)).map f).prod =
        (xs.map (fun d => ((List.ofFn y).map (fun c => f (d.mul c))).prod)).prod := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      change (((List.ofFn y).map d.mul ++ complexPairBlocks ds (List.ofFn y)).map f).prod = _
      rw [List.map_append, List.prod_append, ih, List.map_map]
      rfl
  rw [h]
  simp_rw [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem complexPairLFactor_list_denominator {m n : ℕ}
    (x : Fin m → ComplexCharacterData) (y : Fin n → ComplexCharacterData) (z : ℂ) :
    (complexParameterSystem.pairL (List.ofFn x) (List.ofFn y)).denominator z =
      ∏ i : Fin m, ∏ j : Fin n, (complexParameterSystem.pairL [x i] [y j]).denominator z := by
  simpa only [complexParameterSystem, complexPairLFactor, denominator_complexLFactor,
    complexPairBlocks, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.prod_cons, List.prod_nil, mul_one] using
    complexPairBlocks_list_prod x y (fun d => d.lFactor.denominator z)

private theorem complexPairEpsilon_list {m n : ℕ} (x : Fin m → ComplexCharacterData)
    (y : Fin n → ComplexCharacterData) (a : ℂˣ) (z : ℂ) :
    (complexParameterSystem.pairEpsilon (List.ofFn x) (List.ofFn y) a z : ℂ) =
      ∏ i : Fin m, ∏ j : Fin n, (complexParameterSystem.pairEpsilon [x i] [y j] a z : ℂ) := by
  have h : complexParameterSystem.pairEpsilon (List.ofFn x) (List.ofFn y) a z =
      ∏ i : Fin m, ∏ j : Fin n, complexParameterSystem.pairEpsilon [x i] [y j] a z := by
    simpa only [complexParameterSystem, complexPairEpsilon, complexEpsilon, complexPairBlocks,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
      List.prod_cons, List.prod_nil, mul_one] using
      complexPairBlocks_list_prod x y (fun d => d.epsilon a ‖(a : ℂ)‖₊ (nnnorm_pos.mpr a.ne_zero) z)
  simpa only [map_prod, Units.coeHom_apply] using congrArg (Units.coeHom ℂ) h

variable {N : ℕ} (B : BlockShape N) (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))
  (x : ∀ i, Fin (C i).length → ComplexCharacterData) (s : Fin B.length → ℂ)

/-- The parameter of a refined complex block is the list containing its one character. -/
def complexRefinedListParameters : Fin (B.flatten C).length → List ComplexCharacterData :=
  fun k => [flattenBlockEntries B C x k]

private theorem refinedParameter_zero_apply (q : (i : Fin B.length) × Fin (C i).length) :
    refinedParameter B C (fun _ _ => 0) s (B.flattenBlockEquiv C q) = s q.1 := by
  simp only [refinedParameter, Equiv.symm_apply_apply, Complex.ofReal_zero, add_zero]

private theorem complexRefinedListParameters_apply (q : (i : Fin B.length) × Fin (C i).length) :
    complexRefinedListParameters B C x (B.flattenBlockEquiv C q) = [x q.1 q.2] :=
  congrArg (fun p : (i : Fin B.length) × Fin (C i).length => [x p.1 p.2])
    ((B.flattenBlockEquiv C).symm_apply_apply q)

/-- The cleared complex numerator factors agree under refinement into the list entries. -/
theorem normalizingNumerator_complexStandardRefinement :
    normalizingNumerator complexParameterSystem (refinedPermutation B C σ)
      (complexRefinedListParameters B C x) (refinedParameter B C (fun _ _ => 0) s) =
      normalizingNumerator complexParameterSystem σ (fun i => List.ofFn (x i)) s := by
  unfold normalizingNumerator
  rw [prod_refinedPermutation_inversions B C σ]
  refine Finset.prod_congr rfl fun ij _ => ?_
  simp only [complexRefinedListParameters_apply B C x, List.map_ofFn, List.map_cons,
    List.map_nil, refinedParameter_zero_apply]
  exact (complexPairLFactor_list_denominator (x ij.1) (complexParameterSystem.dual ∘ x ij.2) _).symm

/-- The cleared complex denominator factors agree under refinement into the list entries. -/
theorem normalizingDenominator_complexStandardRefinement (a : ℂˣ) :
    normalizingDenominator complexParameterSystem (refinedPermutation B C σ)
      (complexRefinedListParameters B C x) a (refinedParameter B C (fun _ _ => 0) s) =
      normalizingDenominator complexParameterSystem σ (fun i => List.ofFn (x i)) a s := by
  unfold normalizingDenominator
  rw [prod_refinedPermutation_inversions B C σ]
  refine Finset.prod_congr rfl fun ij _ => ?_
  simp only [complexRefinedListParameters_apply B C x, List.map_ofFn, List.map_cons,
    List.map_nil, refinedParameter_zero_apply, Finset.prod_mul_distrib]
  rw [complexPairEpsilon_list, complexPairLFactor_list_denominator]
  rfl

/-- A complex standard block for unitary character data is irreducible admissible. -/
theorem isIrreducibleAdmissible_complexTemperedStandardBlock {n : ℕ} {ds : List ComplexCharacterData}
    (hn : 0 < n) (hr : ds.length = n) (ht : ∀ x ∈ ds, x.exponent.re = 0) :
    (complexStandardBlock n ds hn hr).IsIrreducibleAdmissible :=
  ⟨complexTemperedStandardIrreducible n ds hr (fun x hx y hy => (ht x hx).trans (ht y hy).symm),
    PrincipalSeries.isAdmissibleGKModule_principalSeriesRep ℂ n _⟩

/-- A list of unitary complex characters is a Langlands parameter of its own standard block. -/
theorem isComplexLanglandsParameter_ownTemperedStandardBlock {n : ℕ} {ds : List ComplexCharacterData}
    (hn : 0 < n) (hr : ds.length = n) (ht : ∀ x ∈ ds, x.exponent.re = 0) :
    IsComplexLanglandsParameter (complexStandardBlock n ds hn hr) ds := by
  have hi := isIrreducibleAdmissible_complexTemperedStandardBlock hn hr ht
  let _ : Nontrivial (complexStandardBlock n ds hn hr).KFinite := hi.1.1
  obtain ⟨v, hv⟩ := exists_ne (0 : (complexStandardBlock n ds hn hr).KFinite)
  refine ⟨hr, List.pairwise_of_forall_mem_list ?_, LinearMap.id,
    fun h => hv (LinearMap.congr_fun h v), ?_⟩
  · intro x hx y hy
    rw [ht x hx, ht y hy]
  · exact isComplexStandardIntertwining_of_mem
      (HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩)

/-- Closed-cone normalized holomorphy for canonical complex tempered standard models. -/
theorem complexStandard_closedConeHolomorphy (a : ℂˣ) (B : BlockShape N)
    (x : ∀ i, Fin (B.size i) → ComplexCharacterData) (hx : ∀ i j, (x i j).exponent.re = 0)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) :
    IsNormalizedHolomorphicAt complexParameterSystem a σ (complexStandardListBlocks B x) s := by
  let C := complexCharacterRefinement B
  let D := B.flatten C
  let e := B.flattenBlockEquiv C
  let y := flattenBlockEntries B C x
  let δ := complexRefinedStandardBlocks B x
  let τ := refinedPermutation B C σ
  let t := refinedParameter B C (fun _ _ => 0) s
  let ds₀ := complexRefinedListParameters B C x
  have hδ (k : Fin D.length) : (δ k).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_complexStandardBlock_singleton (y k)
  have hpar (k : Fin D.length) : IsComplexLanglandsParameter (δ k) [y k] :=
    isComplexLanglandsParameter_complexStandardBlock_singleton (y k)
  have hdisc (k : Fin D.length) : complexParameterSystem.IsDiscrete (y k) := hx (e.symm k).1 (e.symm k).2
  have htcone : ∀ kl ∈ permutationInversions D.length τ, 0 ≤ (t kl.1 - t kl.2).re := by
    intro kl hkl
    have hc := (mem_refinedPermutationInversions_iff B C σ (e.symm kl.1) (e.symm kl.2)).mp (by
      change (e (e.symm kl.1), e (e.symm kl.2)) ∈ _
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hkl)
    simpa only [t, refinedParameter, Complex.ofReal_zero, add_zero, e] using hs _ hc
  obtain ⟨P, HP, hPt⟩ := complexDiscreteSeriesClosedConeHolomorphy a N D δ
    (fun k => ⟨hδ k, _, y k, hpar k, hdisc k, rfl⟩) 1 τ t htcone
  have hval : IsNormalizedValue complexParameterSystem a τ δ t (P.value t) := ⟨P, HP, hPt, rfl⟩
  obtain ⟨Q, hQ, hQs, -⟩ := hval.of_equal_carrier_refinement complexParameterSystem a
    (complexStandard_refinementCarrierEqualities B x σ) (fun k => (hδ k).2) (by
    intro ds hds
    have hds₀ : ds = ds₀ := by
      funext k
      exact List.perm_singleton.mp (complexLanglandsParameter_perm (hδ k) (hds k) (hpar k))
    subst ds
    refine ⟨fun i => List.ofFn (x i), ?_, fun u =>
      ⟨normalizingNumerator_complexStandardRefinement B C σ x u,
        normalizingDenominator_complexStandardRefinement B C σ x u a⟩⟩
    intro i
    apply isComplexLanglandsParameter_ownTemperedStandardBlock
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hz
    exact hx i j)
  exact ⟨Q, hQ, hQs⟩

end Langlands.NormalizedIntertwining.Archimedean

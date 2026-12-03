import Langlands.Automorphic.Unramified.PairFamilyGammaOrderStatement
import Langlands.Automorphic.Unramified.PairFamilyGammaComparison

/-! # The finite-place gamma order of two families of cuspidal pairs -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Langlands.Global.FunctionalEquationComparison Langlands.Global.AdelicFunctoriality
open scoped NumberField Classical

private theorem archimedean_gamma_eq_of_localFactors_inl_eq
    {K : Type*} [Field K] [NumberField K] {L R : FiniteEulerData (AllPlaces K)}
    (h : ∀ x : NumberField.InfinitePlace K, L.localFactors (.inl x) = R.localFactors (.inl x)) :
    L.finiteGamma (archimedeanBlock K) = R.finiteGamma (archimedeanBlock K) := by
  funext z
  refine Finset.prod_congr rfl fun p hp => ?_
  cases p with
  | inl x => rw [h x]
  | inr p => simp [archimedeanBlock] at hp

set_option maxHeartbeats 1500000 in
/-- Compare the two family gamma orders at a finite place by two auxiliary twists,
with ranks that may vary over the indices of each family. -/
theorem pairRankFamilyGammaOrder
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}
    {r t : J → ℕ} {m n : I → ℕ}
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (hD : ∀ j, (D j).HasEngineInputs) (hU : ∀ i, (U i).HasEngineInputs)
    (hη : ∀ j, (η j).HasPrescribedInfinityComponent 1)
    (hGood : CofiniteSphericalPairRankFamilyMatching D η U) (v : FinitePlace F) (s : ℂ) :
    ∑ j, meromorphicOrderAt ((D j).localFactors (η j) (.inr v)).gamma s =
      ∑ w : FinitePlacesAbove E v, ∑ i,
        meromorphicOrderAt ((U i).localFactors 1 (.inr w.1)).gamma s := by
  classical
  obtain ⟨A₀, hMatch₀⟩ := exists_pairFamilyTwistedMatching D η U hGood
  let A := insert v A₀
  have hvA : v ∈ A := Finset.mem_insert_self _ _
  have hMatch (χ : HeckeCharacter F) (p : FinitePlace F) (hp : p ∉ A) :=
    hMatch₀ χ p (fun hp₀ => hp (Finset.mem_insert_of_mem hp₀))
  choose depth hDepth using exists_pairFamilyTwistDepth D η U
  obtain ⟨χ₁, -, -, hχ₁, hDeep₁⟩ := ramifiedTwistIsolation F ∅ A (by simp)
    (fun _ => 1) (fun p => depth p.1) (fun p => (Finset.notMem_empty p.1 p.2).elim)
  have hDisjoint : Disjoint ({v} : Finset (FinitePlace F)) (A.erase v) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  obtain ⟨χ₂, -, hFinite₂, hχ₂, hDeep₂⟩ := ramifiedTwistIsolation F {v} (A.erase v) hDisjoint
    (fun _ => 1) (fun p => depth p.1) (fun _ => ⟨1, Nat.one_pos, pow_one _⟩)
  obtain ⟨B₁, _, a₁, b₁, c₁, d₁, hComparison₁, hLower₁, hUpper₁⟩ :=
    exists_pairFamilyComparisonInputs D η U hD hU hη χ₁ hχ₁ A (hMatch χ₁)
  obtain ⟨B₂, hB₂, a₂, b₂, c₂, d₂, hComparison₂, hLower₂, hUpper₂⟩ :=
    exists_pairFamilyComparisonInputs D η U hD hU hη χ₂ hχ₂ A (hMatch χ₂)
  let ξ₁ : HeckeCharacter E := χ₁.comp (ideleClassNorm (K := F) (L := E))
  let ξ₂ : HeckeCharacter E := χ₂.comp (ideleClassNorm (K := F) (L := E))
  let L₁ : FiniteEulerData (AllPlaces F) :=
    ⟨fun p => localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ₁) p), a₁, b₁⟩
  let L₂ : FiniteEulerData (AllPlaces F) :=
    ⟨fun p => localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ₂) p), a₂, b₂⟩
  let R₁ : FiniteEulerData (AllPlaces F) :=
    ⟨numberFieldProductFactors (fun i => (U i).localFactors ξ₁), c₁, d₁⟩
  let R₂ : FiniteEulerData (AllPlaces F) :=
    ⟨numberFieldProductFactors (fun i => (U i).localFactors ξ₂), c₂, d₂⟩
  have hArch (B : Finset (FinitePlace F)) : archimedeanBlock F ⊆ exceptionalPlaces F B := by
    intro p hp
    cases p with
    | inl x => simp [exceptionalPlaces]
    | inr p => simp [archimedeanBlock] at hp
  have hRetained : insert (Sum.inr v) (archimedeanBlock F) ⊆ exceptionalPlaces F B₂ :=
    Finset.insert_subset_iff.mpr
      ⟨by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hB₂ hvA, hArch B₂⟩
  have hArchL : L₁.finiteGamma (archimedeanBlock F) = L₂.finiteGamma (archimedeanBlock F) :=
    archimedean_gamma_eq_of_localFactors_inl_eq fun x => by
      simp only [L₁, L₂, AutomorphicTwistSetup.localFactors_inl]
  have hArchR : R₁.finiteGamma (archimedeanBlock F) = R₂.finiteGamma (archimedeanBlock F) :=
    archimedean_gamma_eq_of_localFactors_inl_eq fun x => by
      simp only [R₁, R₂, numberFieldProductFactors, placesAbove, Sum.elim_inl, localFactorsProduct,
        Finset.prod_map, Function.Embedding.coeFn_mk, AutomorphicTwistSetup.localFactors_inl]
  have hMeromorphic (χ : HeckeCharacter F) (B : Finset (FinitePlace F))
      (hLower : ∀ j p, p ∈ exceptionalPlaces F B →
        NonzeroMeromorphic ((D j).localFactors (η j * χ) p).gamma)
      (hUpper : ∀ i w, w ∈ exceptionalPlaces E (finitePlacesOver B) →
        NonzeroMeromorphic
          ((U i).localFactors (χ.comp (ideleClassNorm (K := F) (L := E))) w).gamma)
      (p : FinitePlace F) (hp : p ∈ B) :
      (∀ j, MeromorphicAt ((D j).localFactors (η j * χ) (.inr p)).gamma s) ∧
      ∀ (i : I) (w : FinitePlacesAbove E p), MeromorphicAt
        ((U i).localFactors (χ.comp (ideleClassNorm (K := F) (L := E))) (.inr w.1)).gamma s := by
    constructor
    · intro j
      exact (hLower j (.inr p) (by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hp)).1 s
    · intro i w
      have hw : w.1 ∈ finitePlacesOver B := (mem_finitePlacesOver B w.1).mpr
        (by rwa [finitePlacesAbove_under p w])
      exact (hUpper i (.inr w.1)
        (by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hw)).1 s
  have hAux (χ : HeckeCharacter F) (p : FinitePlace F)
      (hDeep : p ∈ A → NontrivialOnPrincipalUnits p (χ.finiteComponent p) (depth p)) :=
    fun hL hR => pairFamilyFiniteGammaOrderMatch D η U χ p s hL hR (by
      by_cases hp : p ∈ A
      · exact Or.inr (hDepth p χ (hDeep hp) s)
      · exact Or.inl (hMatch χ p hp))
  have hLocal := twoTwistGammaOrderMatching (AllPlaces F) (exceptionalPlaces F B₁)
    (exceptionalPlaces F B₂) (archimedeanBlock F) (.inr v) L₁ R₁ L₂ R₂
    (hArch B₁) hRetained (by simp [archimedeanBlock]) hComparison₁ hComparison₂ s
    (congrArg (fun f => meromorphicOrderAt f s) hArchL)
    (congrArg (fun f => meromorphicOrderAt f s) hArchR)
    (by
      intro p hp hNotArch
      cases p with
      | inl x => exact (hNotArch (by simp [archimedeanBlock])).elim
      | inr p =>
        have hB : p ∈ B₁ := by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hp
        obtain ⟨hL, hR⟩ := hMeromorphic χ₁ B₁ hLower₁ hUpper₁ p hB
        exact hAux χ₁ p (fun hpA => hDeep₁ ⟨p, hpA⟩) hL hR)
    (by
      intro p hp hNotRetained
      cases p with
      | inl x => exact (hNotRetained (Finset.mem_insert_of_mem (by simp [archimedeanBlock]))).elim
      | inr p =>
        have hB : p ∈ B₂ := by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hp
        have hpv : p ≠ v := fun h => hNotRetained (by simp [h])
        obtain ⟨hL, hR⟩ := hMeromorphic χ₂ B₂ hLower₂ hUpper₂ p hB
        exact hAux χ₂ p (fun hpA => hDeep₂ ⟨p, Finset.mem_erase.mpr ⟨hpv, hpA⟩⟩) hL hR)
  have hvχ : χ₂.finiteComponent v = 1 := hFinite₂ ⟨v, Finset.mem_singleton_self _⟩
  have hLower (j : J) : (D j).localFactors (η j * χ₂) (.inr v) = (D j).localFactors (η j) (.inr v) := by
    apply (D j).localFactors_inr_of_finiteComponent_eq
    rw [HeckeCharacter.finiteComponent_mul, hvχ]
    apply DFunLike.ext
    intro a
    change (η j).finiteComponent v a * 1 = (η j).finiteComponent v a
    exact mul_one _
  have hUpper (i : I) (w : FinitePlacesAbove E v) :
      (U i).localFactors ξ₂ (.inr w.1) = (U i).localFactors 1 (.inr w.1) := by
    apply (U i).localFactors_inr_of_finiteComponent_eq
    ext a
    rw [Automorphic.Unramified.finiteComponent_comp_ideleClassNorm χ₂ v w a, hvχ]
    rfl
  obtain ⟨hMerL, hMerR⟩ := hMeromorphic χ₂ B₂ hLower₂ hUpper₂ v (hB₂ hvA)
  have hGammaL : (L₂.localFactors (.inr v)).gamma =
      fun z => ∏ j, ((D j).localFactors (η j * χ₂) (.inr v)).gamma z :=
    funext fun z => localFactorsProduct_gamma _ _ z
  have hGammaR : (R₂.localFactors (.inr v)).gamma =
      fun z => ∏ w : FinitePlacesAbove E v, ∏ i, ((U i).localFactors ξ₂ (.inr w.1)).gamma z :=
    funext fun z => (numberFieldProductFactors_finite _ v z).2.2
  have hMerFibre (w : FinitePlacesAbove E v) : MeromorphicAt
      (fun z => ∏ i, ((U i).localFactors ξ₂ (.inr w.1)).gamma z) s :=
    MeromorphicAt.fun_prod fun i _ => hMerR i w
  have hOrderR :
      (∑ w : FinitePlacesAbove E v, meromorphicOrderAt
        (fun z => ∏ i, ((U i).localFactors ξ₂ (.inr w.1)).gamma z) s) =
      ∑ w : FinitePlacesAbove E v, ∑ i,
        meromorphicOrderAt ((U i).localFactors ξ₂ (.inr w.1)).gamma s :=
    Finset.sum_congr rfl fun w _ => meromorphicOrderAt_fun_prod (fun i _ => hMerR i w)
  rw [hGammaL, hGammaR, meromorphicOrderAt_fun_prod (fun j _ => hMerL j),
    meromorphicOrderAt_fun_prod (fun w _ => hMerFibre w), hOrderR] at hLocal
  simpa only [hLower, hUpper] using hLocal

/-- Compare the gamma orders in the fixed-rank setting of `PairFamilyGammaOrderStatement`. -/
theorem pairFamilyGammaOrder : PairFamilyGammaOrderStatement.{uF,uE,uV,uW,uJ,uI} := by
  intro F E _ _ _ _ _ _ _ J _ I _ ψ ψE r t m n D η U hD hU hη hGood v s
  exact pairRankFamilyGammaOrder
    (r := fun _ => r) (t := fun _ => t) (m := fun _ => m) (n := fun _ => n)
    D η U hD hU hη hGood v s

end Langlands.Global.CuspidalPairFunctionalEquation

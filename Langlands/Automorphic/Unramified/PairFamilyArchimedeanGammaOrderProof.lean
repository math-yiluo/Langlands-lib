import Langlands.Automorphic.Unramified.PairFamilyGammaComparison

/-! # The archimedean gamma order of two families of cuspidal pairs -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Langlands.Global.FunctionalEquationComparison Langlands.Global.CompletionPadic
open Langlands.Global.AdelicFunctoriality
open scoped NumberField Classical

private theorem retained_gamma_order_match {P : Type*} [DecidableEq P]
    {D E : FiniteEulerData P} {S A : Finset P} (hAS : A ⊆ S)
    (h : ComparisonInputs D E S) (z : ℂ)
    (hAux : ∀ v ∈ S, v ∉ A → meromorphicOrderAt (D.localFactors v).gamma z =
      meromorphicOrderAt (E.localFactors v).gamma z) :
    meromorphicOrderAt (D.finiteGamma A) z = meromorphicOrderAt (E.finiteGamma A) z := by
  have hOrder (L : FiniteEulerData P) (hL : Admissible L S) (T : Finset P) (hTS : T ⊆ S) :
      meromorphicOrderAt (L.finiteGamma T) z =
        ∑ v ∈ T, meromorphicOrderAt (L.localFactors v).gamma z :=
    meromorphicOrderAt_fun_prod fun v hv => (admissible_gamma_nonzero hL v (hTS hv)).1 z
  have hSum := meromorphicOrderAt_congr (globalFiniteGammaComparison P S D E h z)
  rw [hOrder D h.1 S (Finset.Subset.refl S), hOrder E h.2.1 S (Finset.Subset.refl S)] at hSum
  have hDiff : ∑ v ∈ S \ A, meromorphicOrderAt (D.localFactors v).gamma z =
      ∑ v ∈ S \ A, meromorphicOrderAt (E.localFactors v).gamma z :=
    Finset.sum_congr rfl fun v hv => hAux v (Finset.mem_sdiff.mp hv).1 (Finset.mem_sdiff.mp hv).2
  have hD := Finset.sum_sdiff hAS (f := fun v => meromorphicOrderAt (D.localFactors v).gamma z)
  have hE := Finset.sum_sdiff hAS (f := fun v => meromorphicOrderAt (E.localFactors v).gamma z)
  rw [← hD, ← hE, ← hDiff] at hSum
  have hFinite : ∑ v ∈ S \ A, meromorphicOrderAt (D.localFactors v).gamma z ≠ ⊤ :=
    WithTop.sum_ne_top.mpr fun v hv => (admissible_gamma_nonzero h.1 v (Finset.sdiff_subset hv)).2 z
  rw [hOrder D h.1 A hAS, hOrder E h.2.1 A hAS]
  exact WithTop.add_left_cancel hFinite hSum

private theorem archimedean_gamma_grouped
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {I : Type uI} [Fintype I] (L : I → AllPlaces E → LocalFactors) :
    (fun z => ∏ v ∈ archimedeanBlock F, (numberFieldProductFactors L v).gamma z) =
      fun z => ∏ w ∈ archimedeanBlock E, ∏ i, (L i w).gamma z := by
  have hArch (w : AllPlaces E) : w ∈ archimedeanBlock E ↔ restrictPlace w ∈ archimedeanBlock F := by
    cases w <;> simp [archimedeanBlock, restrictPlace]
  have hUnion : (archimedeanBlock F).biUnion placesAbove = archimedeanBlock E := by
    ext w
    rw [Finset.mem_biUnion, hArch]
    exact ⟨fun ⟨v, hv, hw⟩ => (mem_placesAbove w v).mp hw ▸ hv,
      fun hw => ⟨restrictPlace w, hw, (mem_placesAbove w _).mpr rfl⟩⟩
  have hDisj : (archimedeanBlock F : Set (AllPlaces F)).PairwiseDisjoint
      (placesAbove (E := E)) := by
    intro v _ v' _ hne
    exact Finset.disjoint_left.mpr fun w hw hw' =>
      hne (((mem_placesAbove w v).mp hw).symm.trans ((mem_placesAbove w v').mp hw'))
  funext z
  simp only [numberFieldProductFactors, localFactorsProduct_gamma, ← Finset.prod_biUnion hDisj, hUnion]

private theorem order_prod_archimedean_gamma
    {K : Type*} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {Q : Type*} [Fintype Q] {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K)}
    {r t : Q → ℕ} (D : (j : Q) → AutomorphicTwistSetup ψ (r j) (t j))
    (χ : Q → HeckeCharacter K) (s : ℂ)
    (h : ∀ j, MeromorphicAt ((D j).localFactors (χ j) (.inl (D j).w₀)).gamma s) :
    meromorphicOrderAt
        (fun z => ∏ v ∈ archimedeanBlock K, ∏ j, ((D j).localFactors (χ j) v).gamma z) s =
      ∑ j, meromorphicOrderAt
        (fun z => (D j).infiniteEpsilon z * (D j).dualInfiniteL (1 - z) / (D j).infiniteL z) s := by
  have hProduct :
      (fun z => ∏ v ∈ archimedeanBlock K, ∏ j, ((D j).localFactors (χ j) v).gamma z) =
        fun z => ∏ j, ((D j).localFactors (χ j) (.inl (D j).w₀)).gamma z := by
    funext z
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [archimedeanBlock, Finset.prod_disjSum, Finset.prod_empty, mul_one]
    refine Finset.prod_eq_single (D j).w₀ (fun w _ hw => ?_) (by simp)
    simp [AutomorphicTwistSetup.localFactors, RelativeWeilEngine.lumpedArch, hw, LocalFactors.gamma]
  rw [hProduct, meromorphicOrderAt_fun_prod (fun j _ => h j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  funext z
  simp [AutomorphicTwistSetup.localFactors, RelativeWeilEngine.lumpedArch, LocalFactors.gamma]

set_option maxHeartbeats 2500000 in
/-- Compare the archimedean gamma orders by one highly ramified auxiliary twist and
cancel the matching orders at finite places in the common comparison. -/
theorem pairFamilyArchimedeanGammaOrder :
    PairFamilyArchimedeanGammaOrderStatement.{uF,uE,uV,uW,uJ,uI} := by
  classical
  intro F E _ _ _ _ _ _ _ J _ I _ ψ ψE r t m n D η U hD hU hη hGood s
  obtain ⟨A, hMatch⟩ := exists_pairFamilyTwistedMatching D η U hGood
  choose depth hDepth using exists_pairFamilyTwistDepth D η U
  obtain ⟨χ, -, -, hχ, hDeep⟩ := ramifiedTwistIsolation F ∅ A (by simp)
    (fun _ => 1) (fun v => depth v.1) (fun v => (Finset.notMem_empty v.1 v.2).elim)
  obtain ⟨B, -, a, d, a', d', hComparison, hLower, hUpper⟩ :=
    exists_pairFamilyComparisonInputs D η U hD hU hη χ hχ A (hMatch χ)
  let ξ : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
  let L : FiniteEulerData (AllPlaces F) :=
    ⟨fun v => localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ) v), a, d⟩
  let R : FiniteEulerData (AllPlaces F) :=
    ⟨numberFieldProductFactors (fun i => (U i).localFactors ξ), a', d'⟩
  have hArch : archimedeanBlock F ⊆ exceptionalPlaces F B := by
    intro v hv
    cases v <;> simp_all [archimedeanBlock, exceptionalPlaces]
  have hFinite (v : FinitePlace F) (hv : v ∈ B) :
      meromorphicOrderAt (L.localFactors (.inr v)).gamma s =
        meromorphicOrderAt (R.localFactors (.inr v)).gamma s := by
    apply pairFamilyFiniteGammaOrderMatch D η U χ v s
    · intro j
      exact (hLower j (.inr v) (by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hv)).1 s
    · intro i w
      have hw : w.1 ∈ finitePlacesOver B := (mem_finitePlacesOver B w.1).mpr
        (by rwa [finitePlacesAbove_under v w])
      exact (hUpper i (.inr w.1)
        (by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hw)).1 s
    · by_cases hvA : v ∈ A
      · exact Or.inr (hDepth v χ (hDeep ⟨v, hvA⟩) s)
      · exact Or.inl (hMatch χ v hvA)
  have hOrder := retained_gamma_order_match (D := L) (E := R) hArch hComparison s
    (fun v hv hNotArch => by
      cases v with
      | inl v => exact (hNotArch (by simp [archimedeanBlock])).elim
      | inr v => exact hFinite v (by simpa only [exceptionalPlaces, Finset.inr_mem_disjSum] using hv))
  change meromorphicOrderAt
      (fun z => ∏ v ∈ archimedeanBlock F,
        (localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ) v)).gamma z) s =
    meromorphicOrderAt
      (fun z => ∏ v ∈ archimedeanBlock F,
        (numberFieldProductFactors (fun i => (U i).localFactors ξ) v).gamma z) s at hOrder
  simp only [localFactorsProduct_gamma, archimedean_gamma_grouped] at hOrder
  rw [order_prod_archimedean_gamma D (fun j => η j * χ) s (fun j =>
      (hLower j (.inl (D j).w₀) (by simp [exceptionalPlaces])).1 s),
    order_prod_archimedean_gamma U (fun _ => ξ) s (fun i =>
      (hUpper i (.inl (U i).w₀) (by simp [exceptionalPlaces])).1 s)] at hOrder
  exact hOrder

end Langlands.Global.CuspidalPairFunctionalEquation

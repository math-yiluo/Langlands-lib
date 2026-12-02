import Langlands.Automorphic.HeckeUniformizerValueProduct
import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Automorphic.Unramified.WeakInductionNormTwist
import Langlands.Global.Factors.HeckeFiniteRamification
import Langlands.LocalFactor.DeligneHenniartApproximateRankOne

/-! # Functional-equation comparison of two families under a common determinant twist -/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW uJ uI

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Filter Langlands.Global.FunctionalEquationComparison Langlands.Global.CompletionPadic
open Langlands.Global.AdelicFunctoriality LocalFactor RankinSelberg
open scoped NumberField Classical

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
variable {J : Type uJ} [Fintype J] {I : Type uI} [Fintype I]
variable {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}
variable {r t : J → ℕ} {m n : I → ℕ}

private theorem spherical_twist_mul {a b : ℕ}
    (D : AutomorphicTwistSetup.{uF,uV} ψ a b) (v : FinitePlace F) (hv : D.SphericalAt v)
    (η χ : HeckeCharacter F) (hη : η.IsUnramifiedAt v) (hχ : χ.IsUnramifiedAt v)
    (c : ℂ) (hc : spectralPoint (residueCardinality v) c = (χ.finiteUniformizerValue v : ℂ))
    (z : ℂ) :
    (D.localFactors (η * χ) (.inr v)).lFactor z = (D.localFactors η (.inr v)).lFactor (c + z) ∧
      (D.localFactors (η * χ) (.inr v)).dualLFactor z =
        (D.localFactors η (.inr v)).dualLFactor (-c + z) := by
  have hq := FinitePairFactorChoice.one_lt_residueCardinality v
  obtain ⟨e, he, -⟩ := HighlyRamified.exists_spectralPoint_eq hq
    (η.finiteUniformizerValue v).ne_zero
  have hprod : spectralPoint (residueCardinality v) (e + c) =
      ((η * χ).finiteUniformizerValue v : ℂ) := by
    rw [spectralPoint_add hq, he, hc, HeckeCharacter.finiteUniformizerValue_mul,
      Units.val_mul, mul_comm]
  obtain ⟨hl, hd⟩ := spherical_factors_of_unramified_twist D v hv (η * χ)
    (RelativeWeilEngine.isUnramifiedAt_mul hη hχ) (e + c) hprod z
  refine ⟨?_, ?_⟩
  · rw [hl, (spherical_factors_of_unramified_twist D v hv η hη e he (c + z)).1,
      add_assoc]
  · rw [hd, (spherical_factors_of_unramified_twist D v hv η hη e he (-c + z)).2,
      neg_add, add_assoc]

omit [CompactSpace (AdeleQuotient F)] in
private theorem ramified_mul_of_unramified_left (v : FinitePlace F) (η χ : HeckeCharacter F)
    (hη : η.IsUnramifiedAt v) (hχ : ¬ χ.IsUnramifiedAt v) :
    ¬ (η * χ).IsUnramifiedAt v := by
  intro hprod
  apply hχ
  intro a ha
  have h := hprod a ha
  change η.finiteComponent v a * χ.finiteComponent v a = 1 at h
  rwa [hη a ha, one_mul] at h

omit [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
private theorem spectralPoint_above (v : FinitePlace F) (w : FinitePlacesAbove E v) (c : ℂ) :
    spectralPoint (residueCardinality w.1) c =
      spectralPoint (residueCardinality v) c ^ w.1.asIdeal.inertiaDeg (𝓞 F) := by
  unfold residueCardinality
  rw [Langlands.Global.RankinSelbergGlobal.EqualEulerPointwise.residueCardinality_canonical w.1,
    ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.1.asIdeal,
    ← Langlands.Global.RankinSelbergGlobal.EqualEulerPointwise.residueCardinality_canonical v]
  simp only [spectralPoint, Nat.cast_pow, ← Complex.cpow_nat_mul, Complex.natCast_cpow_natCast_mul]

/-- At an unramified fibre of spherical pairs with unramified initial twists, common
determinant twisting downstairs and norm twisting upstairs preserve matching of the
products of both L-factors. -/
theorem sphericalPairRankFamilyMatching_twist
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (v : FinitePlace F) (hD : ∀ j, (D j).SphericalAt v)
    (hU : ∀ (i : I) (w : FinitePlacesAbove E v), (U i).SphericalAt w.1)
    (he : ∀ w : FinitePlacesAbove E v, w.1.asIdeal.ramificationIdx (𝓞 F) = 1)
    (hη : ∀ j, (η j).IsUnramifiedAt v)
    (hMatch : ∀ z : ℂ,
      ∏ j, ((D j).localFactors (η j) (.inr v)).lFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).lFactor z ∧
      ∏ j, ((D j).localFactors (η j) (.inr v)).dualLFactor z =
        (numberFieldProductFactors (fun i => (U i).localFactors 1) (.inr v)).dualLFactor z)
    (χ : HeckeCharacter F) (z : ℂ) :
    let ξ : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
    ∏ j, ((D j).localFactors (η j * χ) (.inr v)).lFactor z =
      (numberFieldProductFactors (fun i => (U i).localFactors ξ) (.inr v)).lFactor z ∧
    ∏ j, ((D j).localFactors (η j * χ) (.inr v)).dualLFactor z =
      (numberFieldProductFactors (fun i => (U i).localFactors ξ) (.inr v)).dualLFactor z := by
  let ξ : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
  dsimp only
  rw [(numberFieldProductFactors_finite (fun i => (U i).localFactors ξ) v z).1,
    (numberFieldProductFactors_finite (fun i => (U i).localFactors ξ) v z).2.1]
  by_cases hχ : χ.IsUnramifiedAt v
  · obtain ⟨c, hc, -⟩ := HighlyRamified.exists_spectralPoint_eq
      (FinitePairFactorChoice.one_lt_residueCardinality v) (χ.finiteUniformizerValue v).ne_zero
    have hc' (w : FinitePlacesAbove E v) :
        spectralPoint (residueCardinality w.1) c = (ξ.finiteUniformizerValue w.1 : ℂ) := by
      rw [spectralPoint_above, hc, Automorphic.Unramified.comp_ideleClassNorm_finiteUniformizerValue
        χ v w (he w) hχ, Units.val_pow_eq_pow_val]
    have h₁ (j : J) := spherical_twist_mul (D j) v (hD j) (η j) χ (hη j) hχ c hc z
    have h₂ (w : FinitePlacesAbove E v) (i : I) :=
      spherical_factors_of_unramified_twist (U i) w.1 (hU i w) ξ
        ((unramified_comp_ideleClassNorm_iff χ v w (he w)).mpr hχ) c (hc' w) z
    have hl := (hMatch (c + z)).1
    have hd := (hMatch (-c + z)).2
    rw [(numberFieldProductFactors_finite (fun i => (U i).localFactors 1) v (c + z)).1] at hl
    rw [(numberFieldProductFactors_finite (fun i => (U i).localFactors 1) v (-c + z)).2.1] at hd
    simpa only [fun j => (h₁ j).1, fun j => (h₁ j).2,
      fun w i => (h₂ w i).1, fun w i => (h₂ w i).2] using And.intro hl hd
  · have h₁ (j : J) := spherical_factors_of_ramified_twist (D j) v (hD j)
      (η j * χ) (ramified_mul_of_unramified_left v (η j) χ (hη j) hχ) z
    have h₂ (w : FinitePlacesAbove E v) (i : I) :=
      spherical_factors_of_ramified_twist (U i) w.1 (hU i w) ξ
        (fun h => hχ ((unramified_comp_ideleClassNorm_iff χ v w (he w)).mp h)) z
    simp only [fun j => (h₁ j).1, fun j => (h₁ j).2,
      fun w i => (h₂ w i).1, fun w i => (h₂ w i).2, Finset.prod_const_one, and_self]

/-- There is a common exceptional set outside which every auxiliary twist preserves
the matching of the ordinary and dual Euler factors. -/
theorem exists_pairFamilyTwistedMatching
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (hGood : CofiniteSphericalPairRankFamilyMatching D η U) :
    ∃ A : Finset (FinitePlace F), ∀ (χ : HeckeCharacter F) (v : FinitePlace F), v ∉ A →
      ∀ z : ℂ,
        let L := localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ) (.inr v))
        let R := numberFieldProductFactors
          (fun i => (U i).localFactors (χ.comp (ideleClassNorm (K := F) (L := E)))) (.inr v)
        L.lFactor z = R.lFactor z ∧ L.dualLFactor z = R.dualLFactor z := by
  have hbad := Filter.eventually_cofinite.mp hGood
  choose C hC using fun j => HeckeFunctionalEquation.exists_finset_isUnramifiedAt F (η j)
  let A := hbad.toFinset ∪ Finset.univ.biUnion C
  refine ⟨A, fun χ v hv z => ?_⟩
  have h := not_not.mp (fun hn => hv (Finset.mem_union_left _ (hbad.mem_toFinset.mpr hn)))
  exact sphericalPairRankFamilyMatching_twist D η U v h.1 h.2.1 h.2.2.1
    (fun j => hC j v (fun hvj => hv (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hvj⟩)))) h.2.2.2 χ z

omit [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
private theorem normPullback_prescribedInfinity_one (χ : HeckeCharacter F)
    (hχ : χ.HasPrescribedInfinityComponent 1) :
    HeckeCharacter.HasPrescribedInfinityComponent
      (χ.comp (ideleClassNorm (K := F) (L := E))) 1 := by
  apply DFunLike.ext
  intro x
  let y := Units.map (infiniteAdeleNorm (K := F) (L := E)) x
  change χ (ideleClassNorm (K := F) (QuotientGroup.mk (infiniteIdelesInclusion E x))) = 1
  have hy : χ.atInfinity y = 1 := by rw [hχ]; rfl
  change χ (QuotientGroup.mk (infiniteIdelesInclusion F y)) = 1 at hy
  rw [ideleClassNorm_mk]
  refine (congrArg (fun a : Ideles F => χ (QuotientGroup.mk a)) ?_).trans hy
  apply Units.ext
  exact Prod.ext rfl (map_one (finiteAdeleNorm (K := F) (L := E)))

omit [CompactSpace (AdeleQuotient F)] in
private theorem mul_prescribedInfinity_one {η χ : HeckeCharacter F}
    (hη : η.HasPrescribedInfinityComponent 1) (hχ : χ.HasPrescribedInfinityComponent 1) :
    (η * χ).HasPrescribedInfinityComponent 1 := by
  apply DFunLike.ext
  intro x
  have hηx : η.atInfinity x = 1 := by rw [hη]; rfl
  have hχx : χ.atInfinity x = 1 := by rw [hχ]; rfl
  change η.atInfinity x * χ.atInfinity x = 1
  rw [hηx, hχx, mul_one]

omit [CompactSpace (AdeleQuotient F)] in
private theorem nontrivialOnPrincipalUnits_of_le {v : FinitePlace F}
    {χ : (FiniteCompletion F v)ˣ →ₜ* ℂˣ} {a b : ℕ} (h : a ≤ b)
    (hb : NontrivialOnPrincipalUnits v χ b) : NontrivialOnPrincipalUnits v χ a := by
  obtain ⟨x, hx, hχ⟩ := hb
  exact ⟨x, Ideal.pow_le_pow_right h hx, hχ⟩

private def twistConductor {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (χ : HeckeCharacter K) : ℕ :=
  (padicField v).canonicalTopologicalData.multiplicativeConductor
    (quasicharacterBase v (χ.finiteComponent v))

omit [CompactSpace (AdeleQuotient F)] in
private theorem twistConductor_mul_of_lt {v : FinitePlace F} {η χ : HeckeCharacter F}
    (h : twistConductor v η < twistConductor v χ) :
    twistConductor v (η * χ) = twistConductor v χ := by
  unfold twistConductor
  rw [mul_comm η χ]
  exact LocalFactor.NonabelianSystem.DeligneHenniart.multiplicativeConductor_mul_of_lt
    (padicField v).canonicalTopologicalData
    (quasicharacterBase v (χ.finiteComponent v)) (quasicharacterBase v (η.finiteComponent v)) h

/-- At any finite place, a single depth bound makes every gamma order zero after
the auxiliary twist, also above the place after norm pullback. -/
theorem exists_pairFamilyTwistDepth
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (v : FinitePlace F) :
    ∃ a : ℕ, ∀ χ : HeckeCharacter F, NontrivialOnPrincipalUnits v (χ.finiteComponent v) a →
      ∀ z : ℂ,
        (∀ j, meromorphicOrderAt ((D j).localFactors (η j * χ) (.inr v)).gamma z = 0) ∧
        ∀ (i : I) (w : FinitePlacesAbove E v),
          meromorphicOrderAt ((U i).localFactors
            (χ.comp (ideleClassNorm (K := F) (L := E))) (.inr w.1)).gamma z = 0 := by
  choose b hb using fun j => cuspidalPairRamifiedGammaOrder F (D j) v
  choose c hc using fun (i : I) (w : FinitePlacesAbove E v) =>
    cuspidalPairRamifiedGammaOrder E (U i) w.1
  choose d hd using fun (i : I) (w : FinitePlacesAbove E v) =>
    Automorphic.Unramified.weakInductionNormTwistDepth F E v w (c i w)
  let lower : ℕ := ∑ j, (b j + twistConductor v (η j))
  let upper : ℕ := ∑ q : I × FinitePlacesAbove E v, d q.1 q.2
  refine ⟨lower + upper, fun χ hχ z => ⟨?_, ?_⟩⟩
  · intro j
    have hbound : b j + twistConductor v (η j) ≤ lower + upper :=
      (Finset.single_le_sum (f := fun j => b j + twistConductor v (η j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Nat.le_add_right _ _)
    have hcond : lower + upper < twistConductor v χ :=
      LocalFactor.NonabelianBrauer.lt_multiplicativeConductor_of_nontrivialOnPrincipalUnits
        v (χ.finiteComponent v) (lower + upper) hχ rfl
    have hη : twistConductor v (η j) < twistConductor v χ := by omega
    have hχ' : b j ≤ twistConductor v (η j * χ) := by
      rw [twistConductor_mul_of_lt hη]
      omega
    exact hb j _ hχ' z
  · intro i w
    have hd' : d i w ≤ lower + upper :=
      (Finset.single_le_sum (f := fun q : I × FinitePlacesAbove E v => d q.1 q.2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, w))).trans (Nat.le_add_left _ _)
    exact hc i w _ (hd i w χ (nontrivialOnPrincipalUnits_of_le hd' hχ)).le z

set_option maxHeartbeats 2500000 in
/-- Form the comparison inputs for the product of the lower equations and the
grouped product of the upper equations. The individual gamma factors at all
exceptional places also have nonzero meromorphic germs. -/
theorem exists_pairFamilyComparisonInputs
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (hD : ∀ j, (D j).HasEngineInputs) (hU : ∀ i, (U i).HasEngineInputs)
    (hη : ∀ j, (η j).HasPrescribedInfinityComponent 1)
    (χ : HeckeCharacter F) (hχ : χ.HasPrescribedInfinityComponent 1) (A : Finset (FinitePlace F)) :
    let ξ : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
    let L := fun v => localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ) v)
    let R := numberFieldProductFactors (fun i => (U i).localFactors ξ)
    (∀ v ∉ A, ∀ z : ℂ, (L (.inr v)).lFactor z = (R (.inr v)).lFactor z ∧
      (L (.inr v)).dualLFactor z = (R (.inr v)).dualLFactor z) →
    ∃ B : Finset (FinitePlace F), A ⊆ B ∧ ∃ a d a' d' : ℂ → ℂ,
      ComparisonInputs ⟨L, a, d⟩ ⟨R, a', d'⟩ (exceptionalPlaces F B) ∧
      (∀ j v, v ∈ exceptionalPlaces F B →
        NonzeroMeromorphic ((D j).localFactors (η j * χ) v).gamma) ∧
      ∀ i w, w ∈ exceptionalPlaces E (finitePlacesOver B) →
        NonzeroMeromorphic ((U i).localFactors ξ w).gamma := by
  intro ξ L R hMatch
  choose C hC using fun j => hD j (η j * χ) (mul_prescribedInfinity_one (hη j) hχ)
  choose C' hC' using fun i => hU i ξ (normPullback_prescribedInfinity_one χ hχ)
  let B := A ∪ Finset.univ.biUnion C ∪
    (Finset.univ.biUnion fun i => (C' i).image (fun w => w.under (𝓞 F)))
  have hAB : A ⊆ B := fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
  have hCB (j : J) : C j ⊆ B := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hv⟩))
  have hC'B (i : I) : C' i ⊆ finitePlacesOver B := fun w hw => (mem_finitePlacesOver B w).mpr
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩))
  have hLower (j : J) := hC j B (hCB j)
  have hUpper (i : I) := hC' i (finitePlacesOver B) (hC'B i)
  choose σ a d hlower using hLower
  let data (j : J) : FiniteEulerData (AllPlaces F) := ⟨(D j).localFactors (η j * χ), a j, d j⟩
  let bound : ℝ := ∑ j, |σ j|
  have hbound (j : J) : σ j ≤ bound :=
    (le_abs_self _).trans (Finset.single_le_sum (fun k _ => abs_nonneg (σ k)) (Finset.mem_univ j))
  obtain ⟨hA, hP, hEq⟩ := finiteEulerData_product_holds Finset.univ data (exceptionalPlaces F B)
    bound fun j _ =>
      ⟨(hlower j).1, HeckeEulerFamily.hasEulerProductsOutside_mono (hbound j) (hlower j).2.1,
        (hlower j).2.2⟩
  obtain ⟨σ', a', d', hA', hP', hEq'⟩ := numberFieldEquationGrouping F E I
    (fun i => (U i).localFactors ξ) B hUpper
  refine ⟨B, hAB, _, _, a', d', ⟨hA, hA', hEq, hEq', max bound σ', ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact HeckeEulerFamily.hasEulerProductsOutside_mono (le_max_left _ _) hP
  · exact HeckeEulerFamily.hasEulerProductsOutside_mono (le_max_right _ _) hP'
  · exact HeckeEulerFamily.matchesOutside_exceptionalPlaces fun v hv z _ =>
      hMatch v (fun h => hv (hAB h)) z
  · intro j v hv
    exact admissible_gamma_nonzero (hlower j).1 v hv
  · intro i w hw
    obtain ⟨_, _, _, hadm, -, -⟩ := hUpper i
    exact admissible_gamma_nonzero hadm w hw

private theorem analyticAt_finite_epsilon {K : Type*} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)]
    {ψK : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K)} {a b : ℕ}
    (D : AutomorphicTwistSetup ψK a b) (χ : HeckeCharacter K) (v : FinitePlace K) (z : ℂ) :
    AnalyticAt ℂ (D.localFactors χ (.inr v)).epsilonFactor z ∧
      (D.localFactors χ (.inr v)).epsilonFactor z ≠ 0 := by
  let q := residueCardinality v
  let e := (D.finiteData χ v).2.2
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (FinitePairFactorChoice.one_lt_residueCardinality v))
  exact ⟨epsilonMonomial_analyticAt q hq e.1 e.2 z, epsilonMonomial_ne_zero q hq e.1 e.2 z⟩

private theorem analyticAt_prod_nonzero {W : Type*} (A : Finset W) (f : W → ℂ → ℂ) (z : ℂ)
    (h : ∀ w ∈ A, AnalyticAt ℂ (f w) z ∧ f w z ≠ 0) :
    AnalyticAt ℂ (fun s => ∏ w ∈ A, f w s) z ∧ (∏ w ∈ A, f w z) ≠ 0 :=
  ⟨A.analyticAt_fun_prod fun w hw => (h w hw).1,
    Finset.prod_ne_zero_iff.mpr fun w hw => (h w hw).2⟩

private theorem order_gamma_eq_of_pairFactors {L R : LocalFactors} {s : ℂ}
    (hMatch : ∀ z, L.lFactor z = R.lFactor z ∧ L.dualLFactor z = R.dualLFactor z)
    (hL : MeromorphicAt L.gamma s) (hR : MeromorphicAt R.gamma s)
    (hεL : AnalyticAt ℂ L.epsilonFactor s ∧ L.epsilonFactor s ≠ 0)
    (hεR : AnalyticAt ℂ R.epsilonFactor s ∧ R.epsilonFactor s ≠ 0) :
    meromorphicOrderAt L.gamma s = meromorphicOrderAt R.gamma s := by
  have hzero {f : ℂ → ℂ} (ha : AnalyticAt ℂ f s) (hne : f s ≠ 0) :
      meromorphicOrderAt f s = 0 := by
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.mpr hne]
    rfl
  have hEq : R.epsilonFactor * L.gamma = L.epsilonFactor * R.gamma := by
    funext z
    simp only [Pi.mul_apply, LocalFactors.gamma, ← (hMatch z).1, ← (hMatch (1 - z)).2,
      ← mul_div_assoc]
    rw [mul_left_comm]
  have hOrder := congrArg (fun f => meromorphicOrderAt f s) hEq
  simpa only [meromorphicOrderAt_mul hεR.1.meromorphicAt hL,
    meromorphicOrderAt_mul hεL.1.meromorphicAt hR, hzero hεL.1 hεL.2,
    hzero hεR.1 hεR.2, zero_add] using hOrder

/-- The two product gamma orders at a finite place agree when both L-factors match,
or when the constituent gamma orders all vanish. -/
theorem pairFamilyFiniteGammaOrderMatch
    (D : (j : J) → AutomorphicTwistSetup.{uF,uV} ψ (r j) (t j))
    (η : J → HeckeCharacter F)
    (U : (i : I) → AutomorphicTwistSetup.{uE,uW} ψE (m i) (n i))
    (χ : HeckeCharacter F) (v : FinitePlace F) (s : ℂ) :
    let ξ : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
    let L := localFactorsProduct Finset.univ (fun j => (D j).localFactors (η j * χ) (.inr v))
    let R := numberFieldProductFactors (fun i => (U i).localFactors ξ) (.inr v)
    (∀ j, MeromorphicAt ((D j).localFactors (η j * χ) (.inr v)).gamma s) →
    (∀ (i : I) (w : FinitePlacesAbove E v), MeromorphicAt ((U i).localFactors ξ (.inr w.1)).gamma s) →
    ((∀ z : ℂ, L.lFactor z = R.lFactor z ∧ L.dualLFactor z = R.dualLFactor z) ∨
      (∀ j, meromorphicOrderAt ((D j).localFactors (η j * χ) (.inr v)).gamma s = 0) ∧
      ∀ (i : I) (w : FinitePlacesAbove E v),
        meromorphicOrderAt ((U i).localFactors ξ (.inr w.1)).gamma s = 0) →
    meromorphicOrderAt L.gamma s = meromorphicOrderAt R.gamma s := by
  intro ξ L R hD hU h
  have hL : L.gamma = fun z => ∏ j, ((D j).localFactors (η j * χ) (.inr v)).gamma z :=
    funext fun z => localFactorsProduct_gamma _ _ z
  have hR : R.gamma = fun z => ∏ w : FinitePlacesAbove E v, ∏ i,
      ((U i).localFactors ξ (.inr w.1)).gamma z :=
    funext fun z => (numberFieldProductFactors_finite _ v z).2.2
  have hProdU (w : FinitePlacesAbove E v) :
      MeromorphicAt (fun z => ∏ i, ((U i).localFactors ξ (.inr w.1)).gamma z) s :=
    MeromorphicAt.fun_prod fun i _ => hU i w
  rcases h with hMatch | ⟨hZeroD, hZeroU⟩
  · refine order_gamma_eq_of_pairFactors hMatch ?_ ?_ ?_ ?_
    · rw [hL]
      exact MeromorphicAt.fun_prod fun j _ => hD j
    · rw [hR]
      exact MeromorphicAt.fun_prod fun w _ => hProdU w
    · exact analyticAt_prod_nonzero Finset.univ _ s fun j _ =>
        analyticAt_finite_epsilon (D j) (η j * χ) v s
    · have hε : R.epsilonFactor = fun z => ∏ w : FinitePlacesAbove E v, ∏ i,
          ((U i).localFactors ξ (.inr w.1)).epsilonFactor z :=
        funext fun _ => Finset.prod_map _ _ _
      rw [hε]
      exact analyticAt_prod_nonzero Finset.univ _ s fun w _ =>
        analyticAt_prod_nonzero Finset.univ _ s fun i _ => analyticAt_finite_epsilon (U i) ξ w.1 s
  · rw [hL, hR, meromorphicOrderAt_fun_prod (fun j _ => hD j),
      meromorphicOrderAt_fun_prod (fun w _ => hProdU w)]
    have hOrder (w : FinitePlacesAbove E v) : meromorphicOrderAt
        (fun z => ∏ i, ((U i).localFactors ξ (.inr w.1)).gamma z) s = 0 := by
      rw [meromorphicOrderAt_fun_prod (fun i _ => hU i w)]
      simp [hZeroU]
    simp [hZeroD, hOrder]

end Langlands.Global.CuspidalPairFunctionalEquation

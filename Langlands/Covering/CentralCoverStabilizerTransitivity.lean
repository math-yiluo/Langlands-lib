import Langlands.Covering.CentralCoverStabilizerCosetSums

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G U V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (jU : U ⟶ G) (jV : V ⟶ G)

local notation "Uₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range jU)
local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range jV)
local notation "Uᵣ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range jU)
local notation "Vᵣ" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range jV)

section Average

variable [IsAffine U.X.left] [IsAffine V.X.left]
  [IsClosedImmersion jU.hom.hom.left] [IsClosedImmersion jV.hom.hom.left]
  [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range jU))]
  [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range jV))]

set_option maxHeartbeats 1600000 in
/-- The normalized average over a larger radical absorbs the average over a
contained normal radical for a function invariant under its rational points. -/
theorem coverSubgroupConstantTerm_comp_of_le
    (h : SubgroupFunctor.range jU ≤ SubgroupFunctor.range jV)
    (hn : (SubgroupFunctor.range jU).IsNormalizedBy (SubgroupFunctor.range jV))
    (liftU : Uₐ →* E) (liftV : Vₐ →* E) (hc : Continuous liftV)
    (hcompat : ∀ n : Uₐ, liftU n = liftV (AdelicSubgroupPoints.adelicInclusion F G h n))
    (f : E → ℂ) (hf : Continuous f) (hinv : ∀ t ∈ Vᵣ, ∀ e, f (liftV t * e) = f e) (e : E) :
    coverSubgroupConstantTerm jV liftV (coverSubgroupConstantTerm jU liftU f) e =
      coverSubgroupConstantTerm jV liftV f e := by
  classical
  let hcU := AdelicSubgroupPoints.isClosed_adelicPoints_range F G jU
  let hcV := AdelicSubgroupPoints.isClosed_adelicPoints_range F G jV
  let : LocallyCompactSpace Uₐ := hcU.locallyCompactSpace
  let : LocallyCompactSpace Vₐ := hcV.locallyCompactSpace
  let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range jU)) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G _
  let : BorelSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range jV)) :=
    AdelicSubgroupPoints.rationalQuotientBorelSpace F G _
  let jj := AdelicSubgroupPoints.adelicInclusion F G h
  let mU := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range jU)
  let mV := AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G (SubgroupFunctor.range jV)
  let f₀ (n : Vₐ) := f (liftV n * e)
  have hInv (t : Vᵣ) (n : Vₐ) : f₀ (t.val * n) = f₀ n := by
    change f (liftV (t.val * n) * e) = f (liftV n * e)
    rw [map_mul, mul_assoc, hinv _ t.2]
  let fG := LeftCosetSpace.lift Vᵣ f₀ hInv
  have hfGc : Continuous fG :=
    LeftCosetSpace.continuous_lift Vᵣ f₀ hInv (hf.comp (hc.mul (continuous_const (y := e))))
  have hΓ := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range jV)
  let : DiscreteTopology Vᵣ := SetLike.isDiscrete_iff_discreteTopology.mp hΓ
  let : (Measure.count : Measure Vᵣ).IsHaarMeasure := by
    have := LeftCosetSpace.isFiniteMeasureOnCompacts_count Vᵣ hΓ
    exact { toIsOpenPosMeasure := ⟨fun _ _ hs => Measure.count_ne_zero hs⟩ }
  let : IsProbabilityMeasure mU :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  let : IsProbabilityMeasure mV :=
    AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G _
  let : mV.Regular :=
    (AdelicSubgroupPoints.compactCompatibleNormalizedRationalQuotientMeasure F G
      (SubgroupFunctor.range jV)).property.2.regular
  have hj : Uᵣ ≤ (Vᵣ).comap jj := AdelicSubgroupPoints.rationalSubgroup_le_comap_adelicInclusion F G h
  have hjc : Continuous jj := continuous_subtype_val.subtype_mk _
  have hconj := LeftCosetSpace.subgroupAverageConjugation Vᵣ Uᵣ jj hj mU (by
    rintro ⟨_, q, rfl⟩
    let a := AdelicSubgroupPoints.adelicNormalizerConj F G hn
      (AdelicSubgroupPoints.rational F G (SubgroupFunctor.range jV) q⁻¹)
    have ha := AdelicSubgroupPoints.adelicNormalizerConj_mem_rationalSubgroup_iff F G hn q⁻¹
    refine ⟨a, ha, AdelicSubgroupPoints.measurePreserving_rationalQuotientAutomorphism F G _ a ha,
      fun n => ?_⟩
    apply Subtype.ext
    change (a n : AdelicGroupPoints F G) =
      (AdelicSubgroupPoints.rational F G (SubgroupFunctor.range jV) q : AdelicGroupPoints F G)⁻¹ * n *
        (AdelicSubgroupPoints.rational F G (SubgroupFunctor.range jV) q : AdelicGroupPoints F G)
    simp [a])
  have hi := LeftCosetSpace.integral_compactSubgroupAverage Vᵣ Uᵣ jj hj hjc mU hconj
    ((Vᵣ).isClosed_of_isDiscrete hΓ) Measure.count mV
    (AdelicSubgroupPoints.measurePreserving_rightTranslate_of_compactRationalQuotient
      F G (SubgroupFunctor.range jV)) hfGc
  have hR : coverSubgroupConstantTerm jV liftV f e = ∫ x, fG x ∂mV := by
    unfold coverSubgroupConstantTerm
    exact congrArg (fun ψ => ∫ x, ψ x ∂mV) (RankinSelbergGlobal.Unfolding.out_eq_lift Vᵣ f₀ hInv)
  have hL : coverSubgroupConstantTerm jV liftV (coverSubgroupConstantTerm jU liftU f) e =
      ∫ x, LeftCosetSpace.compactSubgroupAverage Vᵣ Uᵣ jj hj mU hconj fG x ∂mV := by
    unfold coverSubgroupConstantTerm
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : LeftCosetSpace.mk Vᵣ x.out = x := Quotient.out_eq x
    rw [← hx, LeftCosetSpace.compactSubgroupAverage_mk, hx]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    obtain ⟨n, rfl⟩ := LeftCosetSpace.mk_surjective Uᵣ y
    rw [LeftCosetSpace.subgroupFiberEval_mk]
    let a := (LeftCosetSpace.mk Uᵣ n).out
    change f (liftU a * (liftV x.out * e)) = f₀ (jj n * x.out)
    rw [hcompat, ← mul_assoc, ← map_mul]
    change f₀ (jj a * x.out) = f₀ (jj n * x.out)
    have ha : n * a⁻¹ ∈ Uᵣ := (LeftCosetSpace.mk_eq_mk_iff Uᵣ _ _).mp (Quotient.out_eq _)
    have hna : jj n * x.out = jj (n * a⁻¹) * (jj a * x.out) := by
      rw [map_mul, map_inv]
      group
    rw [hna, hInv ⟨_, hj ha⟩]
  rw [hL, hi, hR]

end Average

section Compare

variable {P : GroupScheme (Spec (CommRingCat.of F))} (p : P ⟶ G)
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

local notation "wA" => innerAdelicPoint F G w
local notation "wR" => rationalInnerPoint F G w
local notation "stab[" j "]" => stabilizerRationalSubgroup F p j wA

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsTopologicalGroup E] in
/-- Rational product decomposition and compatibility of the lifts identify the
coset sums along the two radicals. -/
theorem coverStabilizerCosetSum_eq_of_le
    (liftU : Uₐ →* E) (liftV : Vₐ →* E)
    (hliftV : IsUnipotentLift π σ Vₐ liftV)
    (h : SubgroupFunctor.range jU ≤ SubgroupFunctor.range jV)
    (hcompat : ∀ t : Uₐ, liftU t = liftV (AdelicSubgroupPoints.adelicInclusion F G h t))
    (hdec : ∀ δ ∈ Vᵣ, ∃ a ∈ stab[jV], ∃ t : Uₐ, t ∈ Uᵣ ∧ δ.val = a.val * t.val)
    (Φ : E → ℂ)
    (hΦP : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e)
    (e : E) :
    coverStabilizerCosetSum p jU w σ liftU Φ e = coverStabilizerCosetSum p jV w σ liftV Φ e := by
  classical
  let incl := AdelicSubgroupPoints.adelicInclusion F G h
  let ψ : Uᵣ →* Vₐ := incl.comp (Uᵣ).subtype
  have hψ : ∀ y, ψ y ∈ Vᵣ := fun y =>
    AdelicSubgroupPoints.rationalSubgroup_le_comap_adelicInclusion F G h y.2
  have hpre : ∀ y, ψ y ∈ stab[jV] ↔ y ∈ (stab[jU]).subgroupOf Uᵣ := by
    intro y
    rw [Subgroup.mem_subgroupOf, mem_stabilizerRationalSubgroup_iff, mem_stabilizerRationalSubgroup_iff]
    exact ⟨fun hy => ⟨y.2, hy.2⟩, fun hy => ⟨hψ y, hy.2⟩⟩
  have hsurj : ∀ b ∈ Vᵣ, ∃ a ∈ stab[jV], ∃ y, b = a * ψ y := by
    intro b hb
    obtain ⟨a, ha, t, ht, hbt⟩ := hdec b hb
    exact ⟨a, ha, ⟨t, ht⟩, Subtype.ext hbt⟩
  let f (a : Vₐ) := Φ ((σ wR)⁻¹ * liftV a * e)
  have hf : ∀ a ∈ stab[jV], ∀ x, f (a * x) = f x := by
    intro a ha x
    change Φ ((σ wR)⁻¹ * liftV (a * x) * e) = Φ ((σ wR)⁻¹ * liftV x * e)
    rw [← coverStabilizerIntegrand_mk p jV w hliftV Φ hΦP,
      ← coverStabilizerIntegrand_mk p jV w hliftV Φ hΦP]
    congr 1
    apply (LeftCosetSpace.mk_eq_mk_iff _ _ _).mpr
    rw [show x * (a * x)⁻¹ = a⁻¹ by group]
    exact (stab[jV]).inv_mem ha
  have key := CosetTransfer.tsum_cosetEquiv ψ ((stab[jU]).subgroupOf Uᵣ) stab[jV] Vᵣ hψ hpre hsurj f hf 1
  simpa only [coverStabilizerCosetSum, f, ψ, incl, mul_one, MonoidHom.coe_comp, Function.comp_apply,
    Subgroup.coe_subtype, hcompat] using key

end Compare

section Stabilizer

variable {P Q J : GroupScheme (Spec (CommRingCat.of F))} (p : P ⟶ G) (q : Q ⟶ G) (j : J ⟶ G)
  (iU : U ⟶ Q) (iV : V ⟶ J)
  [IsAffine U.X.left] [IsAffine V.X.left]
  [IsClosedImmersion (iU ≫ q).hom.hom.left] [IsClosedImmersion (iV ≫ j).hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

local notation "u'" => (iU ≫ q)
local notation "v'" => (iV ≫ j)
local notation "U₁" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range u')
local notation "V₁" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range v')
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range u')
local notation "ΓV" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range v')
local notation "wA" => innerAdelicPoint F G w

/-- A nested constant term of the covering stabilizer integral is the
stabilizer integral for the larger radical when their rational cosets agree. -/
def CoverStabilizerIntegralTransitivityStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range u')) →
  CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range v')) →
  ∀ (liftU : U₁ →* E) (liftV : V₁ →* E), IsUnipotentLift π σ _ liftU → IsUnipotentLift π σ _ liftV →
    ∀ h : SubgroupFunctor.range u' ≤ SubgroupFunctor.range v',
      (SubgroupFunctor.range u').IsNormalizedBy (SubgroupFunctor.range v') →
      (∀ a : U₁, liftU a = liftV (AdelicSubgroupPoints.adelicInclusion F G h a)) →
      (∀ δ ∈ ΓV, ∃ a ∈ stabilizerRationalSubgroup F p v' wA, ∃ t : U₁, t ∈ ΓU ∧ δ.val = a.val * t.val) →
      ∀ Φ : E → ℂ, Continuous Φ →
        (∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e) →
        Continuous (coverStabilizerCosetSum p u' w σ liftU Φ) →
        (∀ e, Integrable (coverStabilizerIntegrand p u' σ liftU w Φ e) (stabilizerMeasure F p u' wA)) →
        (∀ e, Integrable (coverStabilizerIntegrand p v' σ liftV w Φ e) (stabilizerMeasure F p v' wA)) →
        coverSubgroupConstantTerm v' liftV (coverStabilizerIntegral p q iU w (σ := σ) (jV := liftU) Φ) =
          coverStabilizerIntegral p j iV w (σ := σ) (jV := liftV) Φ

set_option maxHeartbeats 1300000 in
theorem coverStabilizerIntegralTransitivity :
    CoverStabilizerIntegralTransitivityStatement p q j iU iV w (π := π) (σ := σ) := by
  intro compactU compactV liftU liftV hliftU hliftV h hn hcompat hdec Φ hΦ hΦP hS hU hV
  let := compactU
  let := compactV
  have hEq := funext (coverStabilizerCosetSum_eq_of_le u' v' p w liftU liftV hliftV h hcompat hdec Φ hΦP)
  let f := coverStabilizerCosetSum p u' w σ liftU Φ
  have hf : ∀ t ∈ ΓV, ∀ e, f (liftV t * e) = f e := by
    intro t ht e
    change coverStabilizerCosetSum p u' w σ liftU Φ (liftV t * e) = _
    simp only [f, hEq]
    exact coverStabilizerCosetSum_mul_left p v' w hliftV Φ hΦP t ht e
  have hEqU := funext fun e =>
    coverStabilizerIntegral_eq_constantTerm_cosetSum p w Φ q iU liftU hliftU hΦ hΦP e (hU e)
  have hEqV := funext fun e =>
    coverStabilizerIntegral_eq_constantTerm_cosetSum p w Φ j iV liftV hliftV hΦ hΦP e (hV e)
  funext e
  rw [hEqU, hEqV]
  change coverSubgroupConstantTerm v' liftV (coverSubgroupConstantTerm u' liftU f) e = _
  rw [coverSubgroupConstantTerm_comp_of_le u' v' h hn liftU liftV hliftV.continuous hcompat f hS hf e]
  simp only [f, hEq]

end Stabilizer

end Langlands.Covering.CentralCover

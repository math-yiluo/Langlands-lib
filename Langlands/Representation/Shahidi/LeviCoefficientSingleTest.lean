import Langlands.Representation.Shahidi.CoarseProductPresentation
import Langlands.Representation.Shahidi.CoefficientGammaProducts
import Langlands.Representation.Shahidi.LeviCoefficientFunctionalEquation
import Langlands.Representation.RankinSelberg.AnalyticBridge

/-! # Determination of the Levi coefficient by a single test at each parameter -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ}
  (A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))
local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- One section on which the coefficient equation holds and whose source
Jacquet value is nonzero, at each parameter in a right half-plane. -/
def HasLeviCoefficientTest (ν νJ : AdditiveHaarMeasure F.Carrier)
    (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ) (C : RatFunc ℂ) : Prop :=
  ∃ R : ℝ, ∀ s : ℂ, R < s.re →
    C.denom.eval (spectralPoint (T).residueCardinality s) ≠ 0 ∧
    ∃ f ∈ (T).shahidiSourceFunctions A.representation B.representation s,
      (∃ z, HasLeviJacquetIntegral m n ψ (pairFunctional ℓA ℓB)
        (rectangularMeasure νJ (n+1) (m+1)) f z ∧ z ≠ 0) ∧
      SatisfiesLeviLocalCoefficientEquation m n ψ (pairRepresentation ha hb A.representation B.representation)
        (pairFunctional ℓA ℓB) (pairFunctional ℓA ℓB)
        (rectangularMeasure ν (n+1) (m+1)) (rectangularMeasure νJ (n+1) (m+1))
        (rectangularMeasure νJ (m+1) (n+1)) f
        (RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality s) C)

set_option maxHeartbeats 1500000 in
/-- Push a nonvanishing coefficient test forward by a map of the second factor. -/
theorem hasLeviCoefficientTest_of_map (ν νJ : AdditiveHaarMeasure F.Carrier)
    (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ) (C : RatFunc ℂ)
    (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))
    (i : S.representation.IntertwiningMap B.representation)
    (hC : (T).IsLeviShahidiLocalCoefficientFor A.representation S.representation ψ
      (rectangularMeasure ν (n+1) (m+1)) (rectangularMeasure νJ (n+1) (m+1))
      (rectangularMeasure νJ (m+1) (n+1)) ℓA (ℓB.comp i.toLinearMap) C) :
    HasLeviCoefficientTest F A B ψ ν νJ ℓA ℓB C := by
  let j := (Representation.Equiv.refl A.representation).toIntertwiningMap
  let L := pairIntertwiningMap ha hb j i
  have hL : (pairFunctional ℓA ℓB).comp L.toLinearMap = pairFunctional ℓA (ℓB.comp i.toLinearMap) :=
    pairFunctional_comp_pairIntertwiningMap ha hb j i ℓA ℓB
  unfold PadicField.TopologicalData.IsLeviShahidiLocalCoefficientFor at hC
  rw [← hL] at hC
  obtain ⟨R, hR⟩ := hC
  refine ⟨R, fun s hs => ?_⟩
  obtain ⟨hd, ⟨f, hf, z, hz, hz₀⟩, h⟩ := hR s hs
  obtain ⟨hc, g, x, y, hg, hx, hy, he⟩ := h f hf
  exact ⟨hd, L ∘ f, (T).shahidiSourceFunctions_comp_pairIntertwiningMap j i s hf,
    ⟨z, hz, hz₀⟩, hc, L ∘ g, x, y, fun k => (hg k).map L, hx, hy, he⟩

open private complexPowerTwist_isOfWhittakerType
  from Langlands.Representation.Shahidi.LeviJacquetHalfPlaneComposition
open private standardCharacter_rankCast from Langlands.Representation.Shahidi.LeviJacquetStabilizationProof
open private comp_mem_functionals from Langlands.Representation.Shahidi.LeviLocalCoefficientExistenceProof

set_option maxHeartbeats 2000000 in
theorem balancedSource_of_whittakerType
    (hA : IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation) (s : ℂ) :
    IsOfWhittakerType (m + 1 + n) (standardCharacter ψ (m + 1 + n))
      ((T).shahidiSource ha hb s A.representation B.representation) :=
  twoBlockInduced_isOfWhittakerType F ψ
    (complexPowerTwist_isOfWhittakerType F ψ A.representation (s / 2) hA)
    (complexPowerTwist_isOfWhittakerType F ψ B.representation (-(s / 2)) hB)

set_option maxHeartbeats 2000000 in
theorem balancedSourceJacquet_of_whittakerType
    (hA : IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0) (ν : AdditiveHaarMeasure F.Carrier) (s : ℂ) :
    ∃ J : glFunctionals ψ (m + 1 + n) ((T).shahidiSource ha hb s A.representation B.representation),
      J.val ≠ 0 ∧ (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ
        ℓA.val ℓB.val (rectangularMeasure ν (n+1) (m+1)) J.val := by
  let J := normalizedTwoBlockLeviJacquetFunctional.{uF,uV} F _ _ ψ ν
    (complexPowerTwist_isOfWhittakerType F ψ A.representation (s / 2) hA)
    (complexPowerTwist_isOfWhittakerType F ψ B.representation (-(s / 2)) hB)
    (complexPowerTwistFunctionalEquiv F ψ A.representation (s / 2) ℓA)
    (complexPowerTwistFunctionalEquiv F ψ B.representation (-(s / 2)) ℓB) hℓA hℓB
  exact ⟨J.val, J.property⟩

set_option maxHeartbeats 1700000 in
private theorem targetWhittaker_of_reverse
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) (s : ℂ)
    (J : glFunctionals ψ (n + 1 + m) ((T).shahidiSource hb ha (-s) π₂ π₁)) :
    J.val.comp ((T).shahidiTargetReversedSourceEquiv s π₁ π₂).toLinearMap ∈
      glFunctionals ψ (m + 1 + n) ((T).shahidiTarget ha hb s π₁ π₂) := by
  let T₀ := F.canonicalTopologicalData
  let e := T₀.shahidiTargetReversedSourceEquiv s π₁ π₂
  intro u f
  let r := swapRank (m + 1) (n + 1) F.Carrier
  let v : upperUnipotent (n + 1 + (m + 1)) F.Carrier :=
    ⟨r.symm u.val, swapRank_mem_upperUnipotent (n + 1) (m + 1) F.Carrier u.property⟩
  have hv : r v.val = u.val := r.apply_symm_apply _
  have hranks : n + 1 + m = m + 1 + n := Nat.add_right_comm n 1 m |>.trans
    ((congrArg (· + 1) (Nat.add_comm n m)).trans (Nat.add_right_comm m n 1))
  have hc : standardCharacter ψ (n + 1 + m) v = standardCharacter ψ (m + 1 + n) u :=
    standardCharacter_rankCast ψ hranks v u hv
  have he : e (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂ (r v.val) f) =
      T₀.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-s) π₂ π₁ v.val (e f) :=
    Representation.IntertwiningMap.isIntertwining
      (ρ := (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂).comp r.toMonoidHom)
      (σ := T₀.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) (-s) π₂ π₁)
      e.toIntertwiningMap v.val f
  rw [hv] at he
  change J.val (e (T₀.shahidiTarget (Nat.succ_pos m) (Nat.succ_pos n) s π₁ π₂ u.val f)) =
    (standardCharacter ψ (m + 1 + n) u : ℂ) * J.val (e f)
  rw [he, ← hc]
  exact J.property v (e f)

set_option maxHeartbeats 2000000 in
private theorem balancedTargetJacquet_of_whittakerType
    (hA : IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0) (ν : AdditiveHaarMeasure F.Carrier) (s : ℂ) :
    ∃ J : glFunctionals ψ (m + 1 + n) ((T).shahidiTarget ha hb s A.representation B.representation),
      (T).IsLeviTargetJacquetFunctional s A.representation B.representation ψ
        ℓA.val ℓB.val (rectangularMeasure ν (m+1) (n+1)) J.val := by
  obtain ⟨J, _, hJ⟩ := balancedSourceJacquet_of_whittakerType F B A ψ hB hA ℓB ℓA hℓB hℓA ν (-s)
  exact ⟨⟨_, targetWhittaker_of_reverse F ψ A.representation B.representation s J⟩,
    (T).isLeviTargetJacquetFunctional_of_reversedSource s A.representation B.representation
      ψ ℓA.val ℓB.val _ _ hJ⟩

set_option maxHeartbeats 4000000 in
/-- For inducing data of Whittaker type and a rational presentation of
the exchange, the equation on one nonzero test determines the full coefficient. -/
theorem leviCoefficientFor_of_singleTest
    (ν νJ : AdditiveHaarMeasure F.Carrier)
    (hA : IsOfWhittakerType m (standardCharacter ψ m) A.representation)
    (hB : IsOfWhittakerType n (standardCharacter ψ n) B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (hω : ∀ i, Classification.HasScalarCharacter (πAB i).representation GeneralLinear.scalar (ω i))
    (hpres : HasExchangePresentation F D πAB τ ν)
    {C : RatFunc ℂ} (ht : HasLeviCoefficientTest F A B ψ ν νJ ℓA.val ℓB.val C) :
    (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      (rectangularMeasure ν (n+1) (m+1)) (rectangularMeasure νJ (n+1) (m+1))
      (rectangularMeasure νJ (m+1) (n+1)) ℓA.val ℓB.val C := by
  obtain ⟨P, hP⟩ := hpres
  obtain ⟨c, hc⟩ := twoBlockIntertwinerPresentation_on_halfPlane ha hb A B ν P hP
  obtain ⟨R, hR⟩ := ht
  refine ⟨max c R, fun s hs => ?_⟩
  obtain ⟨hd, f, hf, ⟨z, hz, hz₀⟩, htest⟩ := hR s ((le_max_right _ _).trans_lt hs)
  refine ⟨hd, ⟨f, hf, z, hz, hz₀⟩, ?_⟩
  obtain ⟨f₀, rfl⟩ := hf
  obtain ⟨J, hne, hJ⟩ := balancedSourceJacquet_of_whittakerType F A B ψ hA hB ℓA ℓB hℓA hℓB νJ s
  obtain ⟨J', hJ'⟩ := balancedTargetJacquet_of_whittakerType F A B ψ hA hB ℓA ℓB hℓA hℓB νJ s
  let U := unsignedActiveIntertwiner ha hb A B ω P s
  let k := RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality s) C
  let := ν.isAddHaar
  have hiff (g : (T).ShahidiSourceSpace ha hb s A.representation B.representation) :=
    satisfiesLeviLocalCoefficientEquation_iff_forms F A.representation B.representation ψ
      _ _ _ ℓA.val ℓB.val s A.isSmooth B.isSmooth J.val J'.val hJ hJ' g (U g)
      (hasIntertwiningIntegral_unsignedBalancedIntertwiner ha hb A B ω ν inferInstance hω s
        (hc s ((le_max_left _ _).trans_lt hs)).2 g) k
  obtain ⟨hk, hval⟩ := (hiff f₀).mp htest
  have hj₀ : J.val f₀ ≠ 0 := by
    rw [← HasActionStableIntegral.unique (leviJacquet_commonAdmissibleTruncations F (n+1) (m+1)) hz (hJ f₀)]
    exact hz₀
  have htype := balancedSource_of_whittakerType F A B ψ hA hB s
  obtain ⟨a, ha'⟩ := htype.eq_smul (ℓ₀ := J) hne ⟨_, comp_mem_functionals J' U⟩
  have he (g : (T).ShahidiSourceSpace ha hb s A.representation B.representation) :
      J'.val (U g) = a * J.val g := LinearMap.congr_fun (congrArg Subtype.val ha') g
  have hka : k * a = 1 := by
    rw [he, ← mul_assoc] at hval
    exact mul_right_cancel₀ hj₀ (hval.trans (one_mul _).symm)
  rintro _ ⟨g, rfl⟩
  refine (hiff g).mpr ⟨hk, ?_⟩
  rw [he, ← mul_assoc, hka, one_mul]

end Langlands.Shahidi

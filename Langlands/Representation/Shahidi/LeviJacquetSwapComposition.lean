import Langlands.Representation.Shahidi.LeviJacquetRankInducedMap
import Langlands.Representation.Shahidi.ThreeBlockLeviJacquetAssociativity

/-!
# Jacquet pullback under two successive block swaps

The swaps of three ordered factors \(A,B,C\) first exchange \(A,B\) and
then exchange \(A,C\). The source is bracketed as \(A(BC)\) and the target
as \((BC)A\).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) {a b c : ℕ}

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

private abbrev swapPredecessors (a b : ℕ) : a + 1 + b = b + 1 + a := by omega

private def blockIdentity {r : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (r + 1) F.Carrier) V) :
    π.IntertwiningMap (π.comp (reindex (R := F.Carrier)
      (finCongr (congrArg (· + 1) (rfl : r = r)))).toMonoidHom) where
  toLinearMap := LinearMap.id
  isIntertwining' g := by
    change LinearMap.id.comp (π g) = (π (reindex (finCongr (rfl : r + 1 = r + 1)) g)).comp _
    rw [reindex_finCongr_rfl, MulEquiv.refl_apply]
    simp

variable {V₁ V₂ V₃ : Type (max uF uV)}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup V₃] [Module ℂ V₃]
  (π₁ : Representation ℂ (GeneralLinear (a + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (b + 1) F.Carrier) V₂)
  (π₃ : Representation ℂ (GeneralLinear (c + 1) F.Carrier) V₃)

local notation "πAB" => twoBlockInduced F a b π₁ π₂
local notation "πBA" => twoBlockInduced F b a π₂ π₁
local notation "πAC" => twoBlockInduced F a c π₁ π₃
local notation "πCA" => twoBlockInduced F c a π₃ π₁
local notation "πBC" => twoBlockInduced F b c π₂ π₃
local notation "AB" => TwoBlockInducedCarrier F a b π₁ π₂
local notation "BA" => TwoBlockInducedCarrier F b a π₂ π₁
local notation "AC" => TwoBlockInducedCarrier F a c π₁ π₃
local notation "CA" => TwoBlockInducedCarrier F c a π₃ π₁
local notation "ABC" => TwoBlockInducedCarrier F a (b + 1 + c) π₁ πBC
local notation "BCA" => TwoBlockInducedCarrier F (b + 1 + c) a πBC π₁
local notation "AB_C" => TwoBlockInducedCarrier F (a + 1 + b) c πAB π₃
local notation "BA_C" => TwoBlockInducedCarrier F (b + 1 + a) c πBA π₃
local notation "B_AC" => TwoBlockInducedCarrier F b (a + 1 + c) π₂ πAC
local notation "B_CA" => TwoBlockInducedCarrier F b (c + 1 + a) π₂ πCA

variable (U : (twoBlockInduced F a b π₁ π₂).IntertwiningMap ((twoBlockInduced F b a π₂ π₁).comp
    (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) (swapPredecessors a b)))).toMonoidHom))
  (V : (twoBlockInduced F a c π₁ π₃).IntertwiningMap ((twoBlockInduced F c a π₃ π₁).comp
    (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) (swapPredecessors a c)))).toMonoidHom))

set_option maxHeartbeats 800000 in
private abbrev swapABLinear : AB_C →ₗ[ℂ] BA_C :=
  (twoBlockInducedMapRank.{uF, max uF uV} F (swapPredecessors a b) (rfl : c = c)
    (V₁ := AB) (V₂ := V₃) (W₁ := BA) (W₂ := V₃) (π₁ := πAB) (π₂ := π₃)
    (σ₁ := πBA) (σ₂ := π₃) U (blockIdentity F (r := c) π₃)).toLinearMap

set_option maxHeartbeats 800000 in
private abbrev swapACLinear : B_AC →ₗ[ℂ] B_CA :=
  (twoBlockInducedMapRank.{uF, max uF uV} F (rfl : b = b) (swapPredecessors a c)
    (V₁ := V₂) (V₂ := AC) (W₁ := V₂) (W₂ := CA) (π₁ := π₂) (π₂ := πAC)
    (σ₁ := π₂) (σ₂ := πCA) (blockIdentity F (r := b) π₂) V).toLinearMap

set_option maxHeartbeats 500000 in
/-- The two induced swaps, composed with the regrouping maps for the source,
intermediate, and target products. -/
def leviJacquetSwapComposition
    (h₁ : IsSmooth π₁) (h₂ : IsSmooth π₂) (h₃ : IsSmooth π₃) :
    ABC →ₗ[ℂ] BCA :=
  let e₁ : AB_C ≃ₗ[ℂ] ABC :=
    (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃ h₁ h₂ h₃).toLinearEquiv
  let e₂ : BA_C ≃ₗ[ℂ] B_AC :=
    (leviJacquetRegrouping.{uF, uV} F π₂ π₁ π₃ h₂ h₁ h₃).toLinearEquiv
  let e₃ : BCA ≃ₗ[ℂ] B_CA :=
    (leviJacquetRegrouping.{uF, uV} F π₂ π₃ π₁ h₂ h₃ h₁).toLinearEquiv
  let a₁ : ABC →ₗ[ℂ] BA_C := swapABLinear.{uF, uV} F π₁ π₂ π₃ U ∘ₗ e₁.symm.toLinearMap
  let a₂ : ABC →ₗ[ℂ] B_AC := e₂.toLinearMap ∘ₗ a₁
  let a₃ : ABC →ₗ[ℂ] B_CA := swapACLinear.{uF, uV} F π₁ π₂ π₃ V ∘ₗ a₂
  e₃.symm.toLinearMap ∘ₗ a₃

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

private abbrev ComputesJacquet (m n : ℕ) {W₁ W₂ : Type (max uF uV)}
    [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    (ρ₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) W₁)
    (ρ₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W₂)
    (ℓ : W₁ →ₗ[ℂ] ℂ) (k : W₂ →ₗ[ℂ] ℂ)
    (J : TwoBlockInducedCarrier F m n ρ₁ ρ₂ →ₗ[ℂ] ℂ) : Prop :=
  ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ k)
    (rectangularMeasure ν (n + 1) (m + 1)) (twoBlockEval F m n ρ₁ ρ₂ f) (J f)

private theorem swapComposition_pullback_of_comparisons
    {X₀ X₁ X₂ X₃ X₄ X₅ : Type uV}
    [AddCommGroup X₀] [Module ℂ X₀] [AddCommGroup X₁] [Module ℂ X₁]
    [AddCommGroup X₂] [Module ℂ X₂] [AddCommGroup X₃] [Module ℂ X₃]
    [AddCommGroup X₄] [Module ℂ X₄] [AddCommGroup X₅] [Module ℂ X₅]
    (e₁ : X₁ ≃ₗ[ℂ] X₀) (e₂ : X₂ ≃ₗ[ℂ] X₃) (e₃ : X₅ ≃ₗ[ℂ] X₄)
    (U : X₁ →ₗ[ℂ] X₂) (V : X₃ →ₗ[ℂ] X₄)
    (J₀ : X₀ →ₗ[ℂ] ℂ) (J₁ : X₁ →ₗ[ℂ] ℂ) (J₂ : X₂ →ₗ[ℂ] ℂ)
    (J₃ : X₃ →ₗ[ℂ] ℂ) (J₄ : X₄ →ₗ[ℂ] ℂ) (J₅ : X₅ →ₗ[ℂ] ℂ)
    (d₁ d₂ : ℂ)
    (he₁ : J₁ = J₀.comp e₁.toLinearMap) (he₂ : J₂ = J₃.comp e₂.toLinearMap)
    (he₃ : J₅ = J₄.comp e₃.toLinearMap)
    (hU : J₂.comp U = (d₁ * 1) • J₁) (hV : J₄.comp V = (1 * d₂) • J₃)
    (f : X₀) :
    J₅ (e₃.symm (V (e₂ (U (e₁.symm f))))) = (d₁ * d₂) * J₀ f := by
  let f₁ := e₁.symm f
  let f₂ := U f₁
  let f₃ := e₂ f₂
  let f₄ := V f₃
  have hfirst : J₁ f₁ = J₀ f := by
    simpa only [f₁, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using LinearMap.congr_fun he₁ f₁
  have hmiddle : J₂ f₂ = J₃ f₃ := LinearMap.congr_fun he₂ f₂
  have hlast : J₅ (e₃.symm f₄) = J₄ f₄ := by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using LinearMap.congr_fun he₃ (e₃.symm f₄)
  have hleft : J₂ f₂ = d₁ * J₁ f₁ := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, mul_one]
      using LinearMap.congr_fun hU f₁
  have hright : J₄ f₄ = d₂ * J₃ f₃ := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, one_mul]
      using LinearMap.congr_fun hV f₃
  calc
    J₅ (e₃.symm f₄) = J₄ f₄ := hlast
    _ = d₂ * J₃ f₃ := hright
    _ = d₂ * J₂ f₂ := congrArg (d₂ * ·) hmiddle.symm
    _ = d₂ * (d₁ * J₁ f₁) := congrArg (d₂ * ·) hleft
    _ = (d₁ * d₂) * J₀ f := by rw [hfirst, ← mul_assoc, mul_comm d₂ d₁]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The pullback scalar for \(A(BC)\to (BC)A\) along the composite of the two
induced swaps is the product of the scalars for the inner forms. -/
theorem leviJacquetSwapComposition_pullback
    (h₁ : IsOfWhittakerType a (standardCharacter ψ a) π₁)
    (h₂ : IsOfWhittakerType b (standardCharacter ψ b) π₂)
    (h₃ : IsOfWhittakerType c (standardCharacter ψ c) π₃)
    (ℓ₁ : glFunctionals ψ a π₁) (ℓ₂ : glFunctionals ψ b π₂) (ℓ₃ : glFunctionals ψ c π₃)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (hℓ₃ : ℓ₃.val ≠ 0)
    (JAB : glFunctionals ψ (a + 1 + b) πAB) (JBA : glFunctionals ψ (b + 1 + a) πBA)
    (JAC : glFunctionals ψ (a + 1 + c) πAC) (JCA : glFunctionals ψ (c + 1 + a) πCA)
    (JBC : glFunctionals ψ (b + 1 + c) πBC)
    (hAB : ComputesJacquet.{uF, uV} F ψ ν a b π₁ π₂ ℓ₁.val ℓ₂.val JAB.val)
    (hBA : ComputesJacquet.{uF, uV} F ψ ν b a π₂ π₁ ℓ₂.val ℓ₁.val JBA.val)
    (hAC : ComputesJacquet.{uF, uV} F ψ ν a c π₁ π₃ ℓ₁.val ℓ₃.val JAC.val)
    (hCA : ComputesJacquet.{uF, uV} F ψ ν c a π₃ π₁ ℓ₃.val ℓ₁.val JCA.val)
    (hBC : ComputesJacquet.{uF, uV} F ψ ν b c π₂ π₃ ℓ₂.val ℓ₃.val JBC.val)
    (J₀ : glFunctionals ψ (a + 1 + (b + 1 + c)) (twoBlockInduced F a (b + 1 + c) π₁ πBC))
    (J₁ : glFunctionals ψ (a + 1 + b + 1 + c) (twoBlockInduced F (a + 1 + b) c πAB π₃))
    (J₂ : glFunctionals ψ (b + 1 + a + 1 + c) (twoBlockInduced F (b + 1 + a) c πBA π₃))
    (J₃ : glFunctionals ψ (b + 1 + (a + 1 + c)) (twoBlockInduced F b (a + 1 + c) π₂ πAC))
    (J₄ : glFunctionals ψ (b + 1 + (c + 1 + a)) (twoBlockInduced F b (c + 1 + a) π₂ πCA))
    (J₅ : glFunctionals ψ (b + 1 + c + 1 + a) (twoBlockInduced F (b + 1 + c) a πBC π₁))
    (hJ₀ : ComputesJacquet.{uF, uV} F ψ ν a (b + 1 + c) π₁ πBC ℓ₁.val JBC.val J₀.val)
    (hJ₁ : ComputesJacquet.{uF, uV} F ψ ν (a + 1 + b) c πAB π₃ JAB.val ℓ₃.val J₁.val)
    (hJ₂ : ComputesJacquet.{uF, uV} F ψ ν (b + 1 + a) c πBA π₃ JBA.val ℓ₃.val J₂.val)
    (hJ₃ : ComputesJacquet.{uF, uV} F ψ ν b (a + 1 + c) π₂ πAC ℓ₂.val JAC.val J₃.val)
    (hJ₄ : ComputesJacquet.{uF, uV} F ψ ν b (c + 1 + a) π₂ πCA ℓ₂.val JCA.val J₄.val)
    (hJ₅ : ComputesJacquet.{uF, uV} F ψ ν (b + 1 + c) a πBC π₁ JBC.val ℓ₁.val J₅.val)
    (d₁ d₂ : ℂ)
    (hU : ∀ f : TwoBlockInducedCarrier F a b π₁ π₂, JBA.val (U f) = d₁ * JAB.val f)
    (hV : ∀ f : TwoBlockInducedCarrier F a c π₁ π₃, JCA.val (V f) = d₂ * JAC.val f)
    (f : ABC) :
    J₅.val (leviJacquetSwapComposition.{uF, uV} F π₁ π₂ π₃ U V h₁.1.1 h₂.1.1 h₃.1.1 f) =
      (d₁ * d₂) * J₀.val f := by
  have he₁ := nestedLeviJacquetFunctional_eq.{uF, uV} F π₁ π₂ π₃ ψ ν
    ℓ₁.val ℓ₂.val ℓ₃.val h₁ h₂ h₃ hℓ₁ hℓ₂ hℓ₃ JAB.val JBC.val J₁ J₀ hAB hBC hJ₁ hJ₀
  have he₂ := nestedLeviJacquetFunctional_eq.{uF, uV} F π₂ π₁ π₃ ψ ν
    ℓ₂.val ℓ₁.val ℓ₃.val h₂ h₁ h₃ hℓ₂ hℓ₁ hℓ₃ JBA.val JAC.val J₂ J₃ hBA hAC hJ₂ hJ₃
  have he₃ := nestedLeviJacquetFunctional_eq.{uF, uV} F π₂ π₃ π₁ ψ ν
    ℓ₂.val ℓ₃.val ℓ₁.val h₂ h₃ h₁ hℓ₂ hℓ₃ hℓ₁ JBC.val JCA.val J₅ J₄ hBC hCA hJ₅ hJ₄
  have hleft := twoBlockLeviJacquetFunctional_inducedMapRank.{uF, max uF uV}
    F (swapPredecessors a b) (rfl : c = c)
    (V₁ := AB) (V₂ := V₃) (W₁ := BA) (W₂ := V₃) (π₁ := πAB) (π₂ := π₃)
    (σ₁ := πBA) (σ₂ := π₃) U (blockIdentity F (r := c) π₃) ψ ν
    JAB.val ℓ₃.val JBA.val ℓ₃.val d₁ 1 (LinearMap.ext hU) (by simp [blockIdentity])
    J₁.val J₂.val hJ₁ hJ₂
  have hright := twoBlockLeviJacquetFunctional_inducedMapRank.{uF, max uF uV}
    F (rfl : b = b) (swapPredecessors a c)
    (V₁ := V₂) (V₂ := AC) (W₁ := V₂) (W₂ := CA) (π₁ := π₂) (π₂ := πAC)
    (σ₁ := π₂) (σ₂ := πCA) (blockIdentity F (r := b) π₂) V ψ ν
    ℓ₂.val JAC.val ℓ₂.val JCA.val 1 d₂ (by simp [blockIdentity]) (LinearMap.ext hV)
    J₃.val J₄.val hJ₃ hJ₄
  let e₁ : AB_C ≃ₗ[ℂ] ABC :=
    (leviJacquetRegrouping.{uF, uV} F π₁ π₂ π₃ h₁.1.1 h₂.1.1 h₃.1.1).toLinearEquiv
  let e₂ : BA_C ≃ₗ[ℂ] B_AC :=
    (leviJacquetRegrouping.{uF, uV} F π₂ π₁ π₃ h₂.1.1 h₁.1.1 h₃.1.1).toLinearEquiv
  let e₃ : BCA ≃ₗ[ℂ] B_CA :=
    (leviJacquetRegrouping.{uF, uV} F π₂ π₃ π₁ h₂.1.1 h₃.1.1 h₁.1.1).toLinearEquiv
  unfold leviJacquetSwapComposition
  with_reducible_and_instances
    exact swapComposition_pullback_of_comparisons.{max uF uV}
      (X₀ := ABC) (X₁ := AB_C) (X₂ := BA_C) (X₃ := B_AC) (X₄ := B_CA) (X₅ := BCA) e₁ e₂ e₃
      (swapABLinear.{uF, uV} F π₁ π₂ π₃ U) (swapACLinear.{uF, uV} F π₁ π₂ π₃ V)
      J₀.val J₁.val J₂.val J₃.val J₄.val J₅.val d₁ d₂ he₁ he₂ he₃ hleft hright f

end Langlands.Shahidi

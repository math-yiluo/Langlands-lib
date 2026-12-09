import Langlands.Representation.Shahidi.LeviJacquetRankChange
import Langlands.Representation.Shahidi.LeviJacquetInducedMap

/-!
# Inducing maps across rank casts

The Levi Jacquet form on a rank-transported normalized product pulls back
through maps of the two inducing factors.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
  {V₁ V₂ W₁ W₂ : Type uV}
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  {π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁}
  {π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂}
  {σ₁ : Representation ℂ (GeneralLinear (m' + 1) F.Carrier) W₁}
  {σ₂ : Representation ℂ (GeneralLinear (n' + 1) F.Carrier) W₂}

local notation "eG" => reindex (R := F.Carrier)
  (finCongr (congrArg₂ (fun i j : ℕ => i + 1 + (j + 1)) hm hn))

variable (a₁ : π₁.IntertwiningMap
    (σ₁.comp (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hm))).toMonoidHom))
  (a₂ : π₂.IntertwiningMap
    (σ₂.comp (reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hn))).toMonoidHom))

set_option maxHeartbeats 800000 in
/-- Induce maps of the two factors, with the target product pulled back along the
entry-preserving total-rank map. -/
def twoBlockInducedMapRank :
    (twoBlockInduced F m n π₁ π₂).IntertwiningMap
      ((twoBlockInduced F m' n' σ₁ σ₂).comp (eG).toMonoidHom) :=
  (twoBlockInducedRankEquiv F hm hn σ₁ σ₂).toIntertwiningMap.comp
    (twoBlockInducedMap F a₁ a₂)

set_option maxHeartbeats 800000 in
/-- Evaluation of the induced map applies the maps of the factors at the
inverse reindex of the evaluation point. -/
theorem twoBlockEval_inducedMapRank
    (f : TwoBlockInducedCarrier F m n π₁ π₂)
    (g : GeneralLinear (m' + 1 + (n' + 1)) F.Carrier) :
    twoBlockEval F m' n' σ₁ σ₂ (twoBlockInducedMapRank F hm hn (σ₁ := σ₁) (σ₂ := σ₂) a₁ a₂ f) g =
      pairIntertwiningMap (Nat.add_one_pos m) (Nat.add_one_pos n) a₁ a₂
        (twoBlockEval F m n π₁ π₂ f ((eG).symm g)) :=
  (twoBlockInducedRankEquiv_eval F hm hn σ₁ σ₂ (twoBlockInducedMap F a₁ a₂ f) g).trans
    (twoBlockEval_inducedMap F a₁ a₂ f ((eG).symm g))

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : AdditiveHaarMeasure F.Carrier)

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pulling back both inducing forms multiplies the stabilized outer form by
the product of the two pullback scalars, including when the ranks are cast. -/
theorem twoBlockLeviJacquetFunctional_inducedMapRank
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (k₁ : W₁ →ₗ[ℂ] ℂ) (k₂ : W₂ →ₗ[ℂ] ℂ) (c₁ c₂ : ℂ)
    (h₁ : k₁.comp a₁.toLinearMap = c₁ • ℓ₁) (h₂ : k₂.comp a₂.toLinearMap = c₂ • ℓ₂)
    (J : TwoBlockInducedCarrier F m n π₁ π₂ →ₗ[ℂ] ℂ)
    (J' : TwoBlockInducedCarrier F m' n' σ₁ σ₂ →ₗ[ℂ] ℂ)
    (hJ : ∀ f, HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (n + 1) (m + 1)) (twoBlockEval F m n π₁ π₂ f) (J f))
    (hJ' : ∀ f, HasLeviJacquetIntegral m' n' ψ (pairFunctional k₁ k₂)
      (rectangularMeasure ν (n' + 1) (m' + 1)) (twoBlockEval F m' n' σ₁ σ₂ f) (J' f)) :
    J'.comp ((twoBlockInducedMapRank F hm hn (σ₁ := σ₁) (σ₂ := σ₂) a₁ a₂).toLinearMap :
      TwoBlockInducedCarrier F m n π₁ π₂ →ₗ[ℂ] TwoBlockInducedCarrier F m' n' σ₁ σ₂) =
      (c₁ * c₂) • J := by
  let E := twoBlockInducedRankEquiv F hm hn σ₁ σ₂
  exact twoBlockLeviJacquetFunctional_inducedMap F a₁ a₂ ψ (rectangularMeasure ν (n + 1) (m + 1))
    ℓ₁ ℓ₂ k₁ k₂ c₁ c₂ h₁ h₂ J (J'.comp E.toLinearMap) hJ fun f =>
      (hasLeviJacquetIntegral_rankEquiv_iff F hm hn σ₁ σ₂ ψ k₁ k₂ ν f (J' (E f))).mp (hJ' (E f))

end Langlands.Shahidi

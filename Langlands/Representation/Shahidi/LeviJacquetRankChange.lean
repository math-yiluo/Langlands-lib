import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Whittaker.TwoBlockOpenCell
import Langlands.Representation.RankinSelberg.Measures
import Langlands.Representation.Induction.RankCast

/-!
# Rank transport of two-block Levi Jacquet integrals

Entry-preserving casts of the two inducing ranks transport the normalized
product and its Levi-stabilized Jacquet integral.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
  {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m' + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n' + 1) F.Carrier) V₂)

local notation "e₁" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hm))
local notation "e₂" => reindex (R := F.Carrier) (finCongr (congrArg (· + 1) hn))
local notation "eG" => reindex (R := F.Carrier)
  (finCongr (congrArg₂ (fun i j : ℕ => i + 1 + (j + 1)) hm hn))
local notation "σ₁" => π₁.comp (MulEquiv.toMonoidHom e₁)
local notation "σ₂" => π₂.comp (MulEquiv.toMonoidHom e₂)

set_option maxHeartbeats 800000 in
/-- Transport a normalized product with entry-preserving casts on both inducing factors
to the original normalized product pulled back along the total-rank cast. -/
def twoBlockInducedRankEquiv :
    (twoBlockInduced F m n σ₁ σ₂).Equiv ((twoBlockInduced F m' n' π₁ π₂).comp (eG).toMonoidHom) := by
  let T := F.canonicalTopologicalData
  letI := T.topology
  letI := T.generalLinearTopologicalGroup (m + 1 + (n + 1))
  letI := T.generalLinearTopologicalGroup (m' + 1 + (n' + 1))
  refine (Induction.comapSmoothInducedEquiv eG
    (continuous_reindex_finCongr _) (continuous_reindex_finCongr_symm _)
    ?_ ?_).symm
  · intro g
    subst m'
    subst n'
    simp only [reindex_finCongr_rfl, MulEquiv.refl_apply]
  · intro q
    subst m'
    subst n'
    simp only [reindex_finCongr_rfl, MulEquiv.refl_apply]
    rfl

local notation "E" => twoBlockInducedRankEquiv F hm hn π₁ π₂

set_option maxHeartbeats 800000 in
/-- Transport acts on sections by precomposing their values with the inverse total-rank cast. -/
theorem twoBlockInducedRankEquiv_eval
    (f : TwoBlockInducedCarrier F m n σ₁ σ₂)
    (g : GeneralLinear (m' + 1 + (n' + 1)) F.Carrier) :
    twoBlockEval F m' n' π₁ π₂ (E f) g = twoBlockEval F m n σ₁ σ₂ f ((eG).symm g) :=
  rfl

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
private local instance : MeasurableSpace F.Carrier := borel _

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
  (ν : AdditiveHaarMeasure F.Carrier)

set_option maxHeartbeats 800000 in
/-- For rectangular measures from the same field Haar measure, changing the
rank expressions leaves the stabilized Jacquet integral unchanged. -/
theorem hasLeviJacquetIntegral_rankEquiv_iff
    (f : TwoBlockInducedCarrier F m n σ₁ σ₂) (z : ℂ) :
    HasLeviJacquetIntegral m' n' ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (n' + 1) (m' + 1))
      (twoBlockEval F m' n' π₁ π₂ (E f)) z ↔
    HasLeviJacquetIntegral m n ψ (pairFunctional ℓ₁ ℓ₂)
      (rectangularMeasure ν (n + 1) (m + 1))
      (twoBlockEval F m n σ₁ σ₂ f) z := by
  rw [show twoBlockEval F m' n' π₁ π₂ (E f) =
    (twoBlockEval F m n σ₁ σ₂ f) ∘ (eG).symm from
      funext (twoBlockInducedRankEquiv_eval F hm hn π₁ π₂ f)]
  subst m'
  subst n'
  simp only [reindex_finCongr_rfl, MulEquiv.refl_symm, MulEquiv.coe_refl, Function.comp_id]

end Langlands.Shahidi

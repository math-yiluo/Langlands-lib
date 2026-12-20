import Langlands.Global.HermitianPlaneNormalization
import Langlands.Global.SimilitudeSingleEntry

/-! # Comparing normalized plane stabilizers suffices for similitude covolumes -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 160000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] multiplierMeasurableSpace multiplierBorelSpace
private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩
variable [IsSimpleRing B] {ι D : Type} [Fintype ι] [DecidableEq ι]
  [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
  {θ : AlgebraInvolution ℚ D} {e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D}
  {d d' : Option ι → D}

/-- The reference level for the involution without a twist. -/
def frameOne (σ : AlgebraInvolution ℚ B) : rationalLevels σ := frameUnitLevel σ 1 σ.map_one

/-- Comparison of plane masses with identical real ball normalization in one
skew basis and equal finite masses at cofinally many weighted levels. -/
def PlaneMassComparison (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (h : IsDiagonalChart σ θ e d) (h' : IsDiagonalChart τ θ e d')
    (z z' : D) (hz : z + θ z = d none) (hz' : z' + θ z' = d' none) : Prop :=
  ∀ {Λ : Subring B} (hΛ : σ.IsStableOrder Λ) {m : ℕ}
    (l : Basis (Fin m) ℤ (frameSkewLattice σ Λ))
    (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ (frameOne σ))))
    (η' : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (frameOne σ:B))))
    (ρ' : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))),
    η.IsHaarMeasure → η'.IsHaarMeasure → ρ.IsHaarMeasure → ρ'.IsHaarMeasure →
    (IsFrameAdjoint.one σ).HasLineBallNormalization (frameOne σ) (frameRealSkewBasis hΛ l) η →
    ht.HasLineBallNormalization a (frameRealSkewBasis hΛ l) η' →
    MatchedFrameLineLevels σ a (frameOne σ) Λ ρ' ρ →
    (IsFrameAdjoint.one σ).planeMass (frameOne σ) h z hz η ρ = ht.planeMass a h' z' hz' η' ρ'

/-- The multiplier quotient and the common trace scale cancel from the
comparison of the two adelic similitude quotients. -/
theorem PlaneMassComparison.covolume (hσ : σ.IsSecondKind) (u : Bˣ) (hu : σ (u:B) = u)
    {ht : IsFrameAdjoint σ (a:B) (σ.hermitianTwist u hu)}
    {h : IsDiagonalChart σ θ e d} {h' : IsDiagonalChart (σ.hermitianTwist u hu) θ e d'}
    {z z' : D} {hz : z + θ z = d none} {hz' : z' + θ z' = d' none}
    (hc : PlaneMassComparison a ht h h' z z' hz hz') :
    TraceCovolumeComparison σ (σ.hermitianTwist u hu) := by
  intro m m' ν ν' hm hν hν'
  obtain ⟨r,f,r',f',c,hm,hm',hd,hd',Λ,hΛ,hf⟩ := hm
  let := hm.haar
  let := hm'.haar
  let := hm.slice_haar
  let := hm'.slice_haar
  let := hm.finite_haar
  let := hm'.finite_haar
  let b := Module.finBasis ℚ B
  let δ : Measure (σ.sliceMultiplierQuotient hσ) := Measure.haar
  obtain ⟨ζ,_,w,w',he,he'⟩ := σ.sliceMultiplier_covolume_factorizations hσ b u hu hν hν' δ
  have hp := σ.hasOpenRationalImage_sliceMultiplierMap hσ b
  have hp' := σ.hasOpenRationalImage_twistSliceMultiplierMap hσ b u hu
  have hj := σ.hasSliceMultiplierCoordinates_sliceMultiplierMap b hσ
  have hj' := σ.hasSliceMultiplierCoordinates_twistSliceMultiplierMap b hσ u hu
  let : Submodule.IsLattice ℚ (frameSkewLattice σ Λ) := frameSkewLattice_isLattice hΛ
  let l := Module.finBasis ℤ (frameSkewLattice σ Λ)
  let β := frameRealSkewBasis hΛ l
  obtain ⟨η,ρ,hη,hρ,hb,hs,hk⟩ := (IsFrameAdjoint.one σ).exists_normalizedPlaneMass
    (a := frameOne σ) h z hz β hj hd hm hp.continuous hp.isOpenMap w
  obtain ⟨η',ρ',hη',hρ',hb',hs',hk'⟩ := ht.exists_normalizedPlaneMass
    (a := a) h' z' hz' β hj' hd' hm' hp'.continuous hp'.isOpenMap w'
  have hmatch := HasFrameLineNormalization.matched hσ hΛ (b := l) hf hs' hs
  have hcmp := hc hΛ l η η' ρ ρ' hη hη' hρ hρ' hb hb' hmatch
  rw [he,he',hk,hk',hcmp]

end Langlands.Global.WeilSiegel

namespace Langlands.Global
open WeilSiegel

/-- It suffices to compare normalized plane masses over a division algebra
at two nonzero levels. The change of the line parameter is represented by
the right quotient of the Gram matrices, even when the involutions were
initially compared by a different twisting unit. -/
theorem unitarySimilitudeInnerTwistCovolume_of_planeMass
    (step : ∀ (B : Type) [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
      (D : Type) [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
      (θ : AlgebraInvolution ℚ D), θ.IsSecondKind → ∀ (n : ℕ) [NeZero n]
      (σ τ : AlgebraInvolution ℚ B), σ.IsSecondKind → ∀
      (e : B ≃ₐ[ℚ] Matrix (Option (Fin n)) (Option (Fin n)) D)
      (c : Fin n → Dˣ) (x y : Dˣ), (∀ i, θ (c i : D) = c i) →
      ∀ (hx : θ (x:D) = x) (hy : θ (y:D) = y)
      (h : IsMatrixAdjoint σ θ e (diagonalGramUnit (adjoinGramEntry c x)))
      (h' : IsMatrixAdjoint τ θ e (diagonalGramUnit (adjoinGramEntry c y)))
      (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ),
      e (a:B) = (↑(diagonalGramUnit (adjoinGramEntry c x))⁻¹ : Matrix (Option (Fin n)) (Option (Fin n)) D) *
        diagonalGramUnit (adjoinGramEntry c y) →
      PlaneMassComparison a ht (isDiagonalChart_of_matrixAdjoint h)
        (isDiagonalChart_of_matrixAdjoint h') ((2:ℚ)⁻¹ • (x:D)) ((2:ℚ)⁻¹ • (y:D))
        (plane_trace_half θ x hx _ (by norm_num)) (plane_trace_half θ y hy _ (by norm_num))) :
    UnitarySimilitudeInnerTwistCovolumeStatement := by
  apply unitarySimilitudeInnerTwistCovolume_of_singleEntry
  intro B _ _ _ _ D _ _ _ θ hθ n _ σ hσ u hu e c x y hc hx hy h h'
  obtain ⟨v,hv,he,hv'⟩ := h.exists_twist _ h'.hermitian
  let a := frameUnitLevel σ v hv
  have ht : IsFrameAdjoint σ (a:B) (σ.hermitianTwist u hu) := by
    refine ⟨v.isUnit,fun t => ?_⟩
    have ht := hv'.intertwines h' t
    simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at ht
    rw [← ht]
    exact (IsFrameAdjoint.twist σ v hv).adjoint t
  intro m m' ν ν' hm hν hν'
  exact PlaneMassComparison.covolume hσ u hu (step B D θ hθ n σ _ hσ e c x y hc hx hy h h' a ht he) hm hν hν'

end Langlands.Global

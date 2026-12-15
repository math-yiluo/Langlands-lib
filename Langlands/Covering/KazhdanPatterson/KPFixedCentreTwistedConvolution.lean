import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameModel
import Langlands.Representation.Hecke.CornerTransport

/-! # Spherical replacement in twisted coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.Hecke.HeckeAlgebra

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  (J : OpenSubgroup G) (hJ : IsCompact (J : Set G))

/-- Convolve a factor in restricted product coordinates by an element of
the corner on an isomorphic group, using the latter group's measure. -/
def kpTwistedConvolution {H : Type} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G)
    (a : Corner μ J hJ) (b : H → ℂ) (y : H) : ℂ :=
  ∫ x, a x * b ((e.symm x)⁻¹ * y) ∂μ

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

variable {i : KTheory.NumberFieldPlace K} {X : Submodule ℂ (Lp ℂ 2 ν)}
local notation "L" => (D.localCocycle i).Extension

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [TotallyDisconnectedSpace G] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]

/-- A twisted local model suffices to compute the multiplier of the
replacement. The model may have no fixed vectors. -/
theorem isKPSphericalReplacement_twisted (e : L ≃ₜ* G) (j : G →* D.cocycle.Extension)
    (he : ∀ x, j x = D.localEmbedding i (e.symm x))
    {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G U}
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (his : IsKPL2RightTranslationIsotypic ν hν ρ j X)
    (hd : fixedVectors ρ J.toSubgroup ≠ ⊥ → Module.finrank ℂ (fixedVectors ρ J.toSubgroup) = 1)
    (a : Corner μ J hJ) (b : L → ℂ) (hb : ∀ k ∈ J, ∀ x, b (e.symm k * x) = b x) :
    IsKPSphericalReplacement hν X i b (kpTwistedConvolution μ J hJ e a b)
      (kpIsotypicCharacter μ hν j X (Character.cornerTestFunction μ J hJ a)) := by
  let : MeasurableSpace L := borel _
  have : BorelSpace L := ⟨rfl⟩
  have : T2Space L := e.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace L := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology L := e.toHomeomorph.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace L := e.toHomeomorph.symm.totallyDisconnectedSpace
  let η := μ.map e.symm
  have : η.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hp : MeasurePreserving e η μ := by
    refine ⟨e.continuous.measurable, ?_⟩
    unfold η
    rw [Measure.map_map (show Measurable e from e.continuous.measurable)
      (show Measurable e.symm from e.symm.continuous.measurable),
      show (e ∘ e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  let B := J.comap e.toMonoidHom e.continuous
  have hB : IsCompact (B : Set L) := e.toHomeomorph.isCompact_preimage.mpr hJ
  have hpull := isAdmissible_comp_continuousMulEquiv ρ e ha
  let f := Corner.pullback e η μ B hB J hJ hp (fun _ => Iff.rfl) a
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    η,inferInstance,B,hB,f,U,inferInstance,inferInstance,_,hpull,
    his.comp_group e.toMonoidHom _ (fun x => (he (e x)).trans
      (congrArg (D.localEmbedding i) (e.symm_apply_apply x))),?_,?_,?_,?_⟩
  · have hBJ : B.toSubgroup.comap e.symm.toMonoidHom = J.toSubgroup := by
      ext x
      change e (e.symm x) ∈ J ↔ x ∈ J
      rw [e.apply_symm_apply]
    rw [fixedVectors_comp_mulEquiv ρ e.toMulEquiv B.toSubgroup]
    change Module.finrank ℂ (fixedVectors ρ (B.toSubgroup.comap e.symm.toMonoidHom)) ≤ 1
    rw [hBJ]
    by_cases hz : fixedVectors ρ J.toSubgroup = ⊥
    · rw [hz]
      simp
    exact (hd hz).le
  · intro k x
    simpa only [e.symm_apply_apply] using hb (e k.val) k.property x
  · funext y
    symm
    refine (integral_map_equiv (μ := μ) e.symm.toHomeomorph.toMeasurableEquiv
      (fun z => f z * b (z⁻¹ * y))).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change a (e (e.symm x)) * b ((e.symm x)⁻¹ * y) = a x * b ((e.symm x)⁻¹ * y)
    rw [e.apply_symm_apply]
  · rw [kpIsotypicCharacter_eq μ ha his hi]
    exact (Character.distribution_cornerTestFunction_pullback e η μ hp B hB J hJ
      (fun _ => Iff.rfl) ρ ha hpull a).symm

end Langlands.KazhdanPatterson

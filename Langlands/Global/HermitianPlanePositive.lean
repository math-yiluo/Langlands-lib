import Langlands.Global.HermitianPlaneSlice

/-! # Positivity of the finite weight in the plane comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory Topology Set NumberField
open scoped TensorProduct ENNReal
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
section General
variable {H P : Type*} [TopologicalSpace H] [TopologicalSpace P] [MeasurableSpace H] [MeasurableSpace P]

/-- A tube mass whose finite weight can be cancelled. -/
structure HasPositiveTubeMass (μ : Measure H) (ν : Measure P) (n : ℕ) (p₀ : P) (sectionMap : P → H)
    (q : H → ℝ) (v w x : ℝ≥0∞) : Prop where
  mass : HasTubeMass μ ν n p₀ sectionMap q v w x
  nonzero : w ≠ 0
  finite : w ≠ ∞

variable [LocallyCompactSpace P] [T2Space P] {μ : Measure H} {ν : Measure P}
    [ν.Regular] [ν.IsOpenPosMeasure] {n : ℕ} {p₀ : P} {sectionMap : P → H}
    {q : H → ℝ} {v w w' x y : ℝ≥0∞}

theorem HasPositiveTubeMass.eq (h : HasPositiveTubeMass μ ν n p₀ sectionMap q v w x)
    (h' : HasPositiveTubeMass μ ν n p₀ sectionMap q v w' y) (he : w = w') : x = y := by
  subst w'
  exact h.mass.unique h'.mass h.nonzero h.finite
end General

open Filter Metric
local notation "Af" => FiniteAdeles ℚ
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
variable {R : Type} [Ring R] [Algebra ℚ R] [Module.Finite ℚ R]
local notation "A" => ℝ ⊗[ℚ] R
local notation "F" => Af ⊗[ℚ] R
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := R) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := R) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := R) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Fˣ := borel _
private local instance : BorelSpace Fˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology Fˣ := by
  let : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Fˣ := by
  let : LocallyCompactSpace Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup planeStabilizer_secondCountable planeStabilizer_locallyCompact
  planeIsometriesOver_locallyCompact
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    {θ : AlgebraInvolution ℚ D} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
    {e f : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d : Option ι → D} {k : Option ι → Dˣ}
    (ht : IsFrameAdjoint σ (a:B) τ) (h : IsDiagonalChart τ θ f d) (b : D)
    (hb : b + θ b = d none)
local notation "c" => (d ∘ some)
local notation "Ar" => ℝ ⊗[ℚ] D
local notation "Xf" => planeSpaceOver ι D Af
local notation "G" => planeIsometriesOver θ c ℝ
local notation "Gf" => planeIsometriesOver θ c Af
local notation "K" => extendedPlaneStabilizer θ c b ℝ
local notation "Kf" => extendedPlaneStabilizer θ c b Af
local notation "L" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)
local notation "Lf" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "Φ" => ht.planeFactorEquiv h b hb ℝ
local notation "Ψ" => ht.planeFactorEquiv h b hb Af
local notation "T" => ht.linePlaneEquiv a h b hb
local notation "πf" => planeFactorProjection θ c b Af
variable (η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (ρ : Measure (frameLineGroup (σ.baseChange (FiniteAdeles ℚ)) ((1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (a:B))))
    [η.IsHaarMeasure] [ρ.IsHaarMeasure]
private local instance : LocallyCompactSpace L :=
  (isClosed_frameLineGroup (σ.baseChange ℝ) (realLevel σ a)).locallyCompactSpace
private local instance : LocallyCompactSpace Lf :=
  (isClosed_frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))).locallyCompactSpace
private local instance : SecondCountableTopology Lf := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : T2Space G := pairingIsometryT2 ℝ _
private local instance : T2Space Gf := pairingIsometryT2 Af _
private local instance : IsTopologicalGroup G := pairingIsometryTopologicalGroup ℝ _
private local instance : IsTopologicalGroup Gf := pairingIsometryTopologicalGroup Af _

variable [Nontrivial B] {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
local notation "r" => ht.realPlaneExp a h b hb β.equivFun.symm
variable [Nonempty ι] {m j : ℕ} (α : Basis (Fin m) ℚ ((ι → D) × D × D))
    (γ : Basis (Fin j) ℚ (rationalLevels θ))
    {dx : Measure (ι → ℝ ⊗[ℚ] D)} {dw : Measure θ.realSkew} {dy : Measure (ℝ ⊗[ℚ] D)ˣ}
    {ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hc : ∀ j, θ (d (some j)) = d (some j)) (hθ : θ.IsSecondKind)
    (i : rationalLevels θ) (hi : b = planeParameter θ i)
    (μ : Measure (planeIsometriesOver θ (d ∘ some) ℝ))
    (μf : Measure (planeIsometriesOver θ (d ∘ some) (FiniteAdeles ℚ)))
    [μ.IsHaarMeasure] [μf.IsHaarMeasure]
local notation "W" => realPlaneSection θ c hc
local notation "cs" => (fun j => (1:ℝ) ⊗ₜ[ℚ] d (some j))
local notation "J" => LinearMap.comp (gramRows e k ℝ) (ContinuousLinearMap.toLinearMap (frameBallSkew σ β.equivFun.symm))


include hθ hi in
theorem IsWeightedGramChart.positiveTubeMass (hw : IsWeightedGramChart e k (a:B) f d)
    (u : ι → ℝ ⊗[ℚ] D) (hu : ∀ j, cs j * u j = 1)
    (hν : IsNormalizedPlaneFamily α θ c γ dx dw dy ν) (hη : ht.HasLineBallNormalization a β η)
    {C : Set Gf} {w : ℝ≥0∞} (hf : ht.HasFinitePlaneMass a h b hb ρ (ν i) C w)
    (hp : μf C ≠ 0) :
    HasPositiveTubeMass (μf C • μ) (dx.prod (dw.prod dy)) n (0,0,1) (W)
      (tubeObservation (J) (planeBlockEntries θ c ℝ u))
      ((μ.prod μf) (planeIsometryDomain θ c)) w (ht.planeMass a h b hb η ρ) := by
  refine ⟨hw.hasTubeMass ht h b hb η ρ β α γ hc hθ i hi μ μf u hu hν hη hf,?_,?_⟩
  swap
  · obtain ⟨_,_,_,_,_,hd,ho,rfl⟩ := hf
    exact ENNReal.mul_ne_top hd ho
  have : (η.prod ρ).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : ((η.prod ρ).map (T)).IsHaarMeasure := (T).isHaarMeasure_map _
  have : (μ.prod μf).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  have : IsFiniteMeasureOnCompacts (ν i) := hν.finite_on_compacts α θ c γ i
  obtain ⟨s,hs⟩ := hν.exists_massScale α θ c hc (fun t => h.units (some t)) hθ γ
    (μ.prod μf) i b hi ((η.prod ρ).map (T))
  obtain ⟨D₀,O,hr,hC,hO,_,_,rfl⟩ := hf
  have hs' := hs.uniform
  rw [planeProjection_prod,adelicPlaneInclusion,adelicPlaneFiber] at hs'
  have ho := ht.isOrbitTube h b hb β.equivFun.symm hc i hi dx dw dy
  have hc' := hw.isTubeChart ht h b hb β.equivFun.symm hc i hi u hu
  obtain ⟨hr',hm,hb',_⟩ := ho.rectangle 1 (Or.inl isOpen_univ)
  have hpos : μ (chartTube (orbitTubeMap (r) (W)) univ 1) ≠ 0 := by
    refine (μ.measure_pos_of_mem_nhds (x := W (0,0,1)) ?_).ne'
    rw [← hc'.nhds]
    exact image_mem_map (prod_mem_nhds (ball_mem_nhds _ one_pos) univ_mem)
  have he := hs'.mass (IsOrbitRectangle.prod _ _ _ _ _ hr' hr) (hm.prod hC) (hb'.prod hO)
  rw [ht.planeProduct_tube h b hb η ρ β _ D₀,Measure.prod_prod,Measure.prod_prod] at he
  have hn := mul_ne_zero (mul_ne_zero hpos hp) hs'.witness.1
  rw [← he] at hn
  obtain ⟨hl,hr₀⟩ := mul_ne_zero_iff.mp hn
  exact mul_ne_zero (mul_ne_zero_iff.mp hl).2 (mul_ne_zero_iff.mp hr₀).2

open Langlands.Shimura.AlgebraInvolution RationalLattice
variable {v : ι → FiniteAdeles ℚ ⊗[ℚ] D} {Γ : Subring B} {Λ : Subring D} {N M : ℕ}
    (H : IsPlaneCongruenceLevel (θ.baseChange (FiniteAdeles ℚ))
      (fun j => (1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (d ∘ some) j) v (finiteAdelicOrder Λ) N (planeGramLattice e k Γ M))

include hθ hi in
/-- A compact open congruence subgroup gives a cancellable finite weight. -/
theorem IsWeightedGramChart.congruenceTubeMass (hw : IsWeightedGramChart e k (a:B) f d)
    (u : ι → ℝ ⊗[ℚ] D) (hu : ∀ j, cs j * u j = 1)
    (hν : IsNormalizedPlaneFamily α θ c γ dx dw dy ν) (hη : ht.HasLineBallNormalization a β η)
    (hΓ : σ.IsStableOrder Γ) (hi' : b ∈ Λ)
    (ho : IsOpen (SetLike.coe H.subgroup)) (hs : IsCompact (SetLike.coe H.subgroup)) :
    HasPositiveTubeMass (μf (SetLike.coe H.subgroup) • μ) (dx.prod (dw.prod dy)) n (0,0,1) (W)
      (tubeObservation (J) (planeBlockEntries θ c ℝ u))
      ((μ.prod μf) (planeIsometryDomain θ c))
      (ρ (frameLineLevel σ a Γ M) * ν i (H.orbit ((1:Af) ⊗ₜ[ℚ] b)))
      (ht.planeMass a h b hb η ρ) := by
  have : IsFiniteMeasureOnCompacts (ν i) := hν.finite_on_compacts α θ c γ i
  exact hw.positiveTubeMass ht h b hb η ρ β α γ hc hθ i hi μ μf u hu hν hη
    (hw.hasFinitePlaneMass ht h b hb H hΓ hi' ρ (ν i) ho hs).1
    (ho.measure_pos μf ⟨1,H.subgroup.one_mem⟩).ne'

end Langlands.Global.WeilSiegel

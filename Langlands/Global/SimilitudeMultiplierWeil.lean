import Langlands.Global.SimilitudeMultiplierQuotient

/-! # Weil factorization over the multiplier quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.QuotientIntegration
  Topology
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ : AlgebraInvolution ℚ B)

private local instance sliceT2 : T2Space σ.SlicePoints := σ.slicePoints_t2Space

private local instance sliceLocallyCompact : LocallyCompactSpace σ.SlicePoints :=
  σ.slicePoints_locallyCompactSpace

private local instance sliceSecondCountable : SecondCountableTopology σ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (σ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology σ ℝ
  let : SecondCountableTopology σ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (σ.realSlice : Set (σ.Points ℝ))
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (σ.realSlice × σ.FiniteAdelicPoints))

private local instance rationalSliceDiscrete [Nontrivial B] :
    DiscreteTopology σ.rationalSliceSubgroup :=
  SetLike.isDiscrete_iff_discreteTopology.mp σ.isDiscrete_rationalSliceSubgroup

variable [IsSimpleRing B] (hσ : σ.IsSecondKind)

local notation "Q" => σ.sliceMultiplierQuotient hσ
local notation "Δ" => σ.rationalMultiplierImage hσ

/-- The Borel measurable space for the quotient topology on the multiplier image. -/
@[instance_reducible]
def multiplierMeasurableSpace : MeasurableSpace Q := borel Q

attribute [local instance] multiplierMeasurableSpace
local instance multiplierBorelSpace : BorelSpace Q := ⟨rfl⟩

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => σ.hermitianTwist a ha
local notation "p" => σ.sliceMultiplierMap hσ b
local notation "p'" => σ.twistSliceMultiplierMap hσ b a ha
local notation "Γ" => σ.rationalSliceSubgroup
local notation "Γ'" => rationalSliceSubgroup (σ.hermitianTwist a ha)

set_option maxHeartbeats 1500000 in
/-- The two slice covolumes factor over the same rational multiplier quotient,
with kernel measures normalized by the given Haar measure on the multiplier group. -/
theorem sliceMultiplier_covolume_factorizations
    {m : Measure σ.SlicePoints} [m.IsHaarMeasure]
    {m' : Measure (τ).SlicePoints} [m'.IsHaarMeasure]
    {ν : Measure (LeftQuotient Γ)} {ν' : Measure (LeftQuotient Γ')}
    (hν : IsCompatible Γ m Measure.count ν) (hν' : IsCompatible Γ' m' Measure.count ν')
    (μQ : Measure Q) [μQ.IsHaarMeasure] :
    ∃ νQ : Measure (LeftQuotient Δ), IsCompatible Δ μQ Measure.count νQ ∧
      ∃ (w : OpenImageKernelWeilData (p) Γ m μQ)
        (w' : OpenImageKernelWeilData (p') Γ' m' μQ),
        ν Set.univ = w.rationalQuotientMeasure Set.univ * νQ Set.univ ∧
        ν' Set.univ = w'.rationalQuotientMeasure Set.univ * νQ Set.univ := by
  have hp := σ.hasOpenRationalImage_sliceMultiplierMap hσ b
  have hp' := σ.hasOpenRationalImage_twistSliceMultiplierMap hσ b a ha
  obtain ⟨νQ, hνQ⟩ := compatibleMeasureExists_counting Δ μQ
  let w := openImageKernelWeilData (μD := μQ) (p) Γ hp.continuous hp.isOpenMap hν
  let w' := openImageKernelWeilData (μD := μQ) (p') Γ' hp'.continuous hp'.isOpenMap hν'
  exact ⟨νQ, hνQ, w, w',
    OpenImageKernelWeilData.measure_univ (p) Γ w Δ hp.continuous hp.isOpenMap
      hp.image hp.cover hν hνQ,
    OpenImageKernelWeilData.measure_univ (p') Γ' w' Δ hp'.continuous hp'.isOpenMap
      hp'.image hp'.cover hν' hνQ⟩

end Langlands.Shimura.AlgebraInvolution

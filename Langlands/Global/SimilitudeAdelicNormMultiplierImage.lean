import Langlands.Global.AdelicTorusOpenImage
import Langlands.Global.SimilitudeConnectedKernels
import Langlands.Global.SimilitudeRationalFiniteNormMultiplier
import Langlands.Global.SimilitudeSliceWeilFibration

/-! # Rational coset coverage for the adelic norm-multiplier maps -/

noncomputable section

open CategoryTheory MeasureTheory
  Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B)
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind)

local notation "D" => σ.rationalNormMultiplierGroupScheme hσ
local notation "T" => σ.rationalNormMultiplierNormOne hσ
local notation "Δ" => σ.rationalNormMultiplierSubgroup hσ
local notation "G" => SchemeModel.groupScheme b σ
local notation "Γ" => σ.rationalSliceSubgroup

/-- Norm and multiplier on the full adelic group of the rational similitude scheme. -/
abbrev rationalNormMultiplierAdelicMap :
    AdelicGroupPoints ℚ G →* AdelicGroupPoints ℚ D :=
  AdelicGroupPoints.map ℚ G D (σ.rationalNormMultiplierHom b hσ)

set_option maxHeartbeats 850000 in
/-- Every rational coset in the adelic target meets the image of the norm-multiplier map. -/
theorem exists_mul_rationalNormMultiplierAdelicMap_inv_mem_rationalSubgroup
    (y : AdelicGroupPoints ℚ D) :
    ∃ x : AdelicGroupPoints ℚ G,
      y * (σ.rationalNormMultiplierAdelicMap b hσ x)⁻¹ ∈ rationalSubgroup ℚ D :=
  exists_mul_map_inv_mem_rationalSubgroup_of_isTorus D G (σ.rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierGroupScheme_isTorus hσ)
    (σ.isOpenMap_rationalNormMultiplierHom b hσ)
    (σ.rationalNormMultiplierHom_finiteCompletion_surjective b hσ) y

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => σ.hermitianTwist a ha
local notation "G'" => SchemeModel.groupScheme b (τ)
local notation "Γ'" => rationalSliceSubgroup (τ)
local notation "p" => σ.rationalNormMultiplierSliceMap b hσ
local notation "p'" => σ.rationalTwistNormMultiplierSliceMap b hσ a ha

/-- The full adelic norm-multiplier map for the hermitian twist, with the original target. -/
abbrev rationalTwistNormMultiplierAdelicMap :
    AdelicGroupPoints ℚ G' →* AdelicGroupPoints ℚ D :=
  AdelicGroupPoints.map ℚ G' D (σ.rationalTwistNormMultiplierHom b hσ a ha)

set_option maxHeartbeats 850000 in
/-- Every rational coset in the common adelic target meets the twisted image. -/
theorem exists_mul_rationalTwistNormMultiplierAdelicMap_inv_mem_rationalSubgroup
    (y : AdelicGroupPoints ℚ D) :
    ∃ x : AdelicGroupPoints ℚ G',
      y * (σ.rationalTwistNormMultiplierAdelicMap b hσ a ha x)⁻¹ ∈ rationalSubgroup ℚ D :=
  exists_mul_map_inv_mem_rationalSubgroup_of_isTorus D G'
    (σ.rationalTwistNormMultiplierHom b hσ a ha)
    (σ.rationalNormMultiplierGroupScheme_isTorus hσ)
    (σ.isOpenMap_rationalTwistNormMultiplierHom b hσ a ha)
    (σ.rationalTwistNormMultiplierHom_finiteCompletion_surjective b hσ a ha) y

set_option maxHeartbeats 1500000 in
/-- The two slice covolumes factor through their kernel covolumes and the same
counting quotient of the norm-one torus. -/
theorem rationalNormMultiplierSlice_covolume_factorizations
    {m : Measure σ.SlicePoints} [m.IsHaarMeasure]
    {m' : Measure (τ).SlicePoints} [m'.IsHaarMeasure]
    {ν : Measure (LeftQuotient Γ)} {ν' : Measure (LeftQuotient Γ')}
    (hν : IsCompatible Γ m Measure.count ν) (hν' : IsCompatible Γ' m' Measure.count ν')
    (μD : Measure T) [μD.IsHaarMeasure] :
    ∃ νD : Measure (LeftQuotient Δ), IsCompatible Δ μD Measure.count νD ∧
      ∃ (w : OpenImageKernelWeilData (p).toMonoidHom Γ m μD)
        (w' : OpenImageKernelWeilData (p').toMonoidHom Γ' m' μD),
        ν Set.univ = w.rationalQuotientMeasure Set.univ * νD Set.univ ∧
        ν' Set.univ = w'.rationalQuotientMeasure Set.univ * νD Set.univ :=
  σ.rationalNormMultiplierSlice_measure_univ_factorizations hσ b a ha
    (σ.isOpenMap_rationalNormMultiplierHom b hσ)
    (σ.isOpenMap_rationalTwistNormMultiplierHom b hσ a ha)
    (σ.exists_mul_rationalNormMultiplierAdelicMap_inv_mem_rationalSubgroup b hσ)
    (σ.exists_mul_rationalTwistNormMultiplierAdelicMap_inv_mem_rationalSubgroup b hσ a ha)
    hν hν' μD

end Langlands.Shimura.AlgebraInvolution

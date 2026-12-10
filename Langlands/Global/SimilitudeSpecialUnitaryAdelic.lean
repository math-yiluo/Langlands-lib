import Langlands.Global.AdelicWeilNormOneQuotientEmbedding
import Langlands.Global.SimilitudeAdelicNormMultiplierImage
import Langlands.Global.SimilitudeSliceKernel
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient

/-! # Special unitary quotients in the similitude covolume factorization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
  Langlands.BaseChange Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.GroupScheme Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints
  Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Global.AdelicGroupPoints

variable {k : Type u} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} (e : G ≅ H)

/-- A group scheme isomorphism induces a topological group isomorphism on adelic points. -/
def continuousMulEquivOfIso : AdelicGroupPoints k G ≃ₜ* AdelicGroupPoints k H where
  toMulEquiv := isoPointsEquiv e ((algSpec (CommRingCat.of k)).obj
    (Opposite.op (CommAlgCat.of k (Adeles k))))
  continuous_toFun := (AdelicGroupPoints.map k G H e.hom).continuous
  continuous_invFun := (AdelicGroupPoints.map k H G e.inv).continuous

/-- The adelic isomorphism carries the rational subgroup onto the rational subgroup. -/
theorem map_rationalSubgroup_continuousMulEquivOfIso :
    (rationalSubgroup k G).map (continuousMulEquivOfIso e).toMonoidHom = rationalSubgroup k H := by
  let e₀ := isoPointsEquiv e ((algSpec (CommRingCat.of k)).obj
    (Opposite.op (CommAlgCat.of k k)))
  have hr (q : RationalGroupPoints k G) :
      continuousMulEquivOfIso e (rational k G q) = rational k H (e₀ q) :=
    (DFunLike.congr_fun (rational_naturality k G e.hom) q).symm
  ext x
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨e₀ q, (hr q).symm⟩
  · rintro ⟨q, rfl⟩
    refine ⟨rational k G (e₀.symm q), ⟨_, rfl⟩, ?_⟩
    change continuousMulEquivOfIso e (rational k G (e₀.symm q)) = rational k H q
    rw [hr, MulEquiv.apply_symm_apply]

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem subgroup_map_equiv_symm {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (Γ : Subgroup G) :
    (Γ.map e.toMonoidHom).map e.symm.toMonoidHom = Γ := by
  have he : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x
    exact e.symm_apply_apply x
  rw [Subgroup.map_map, he, Subgroup.map_id]

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)
  (hσ : σ.IsSecondKind)

local notation "F" => σ.rationalFixedCenter
local notation "E" => RationalCenter B

local instance : FiniteDimensional F B :=
  Module.Finite.of_restrictScalars_finite ℚ F B

local notation "U" => UnitaryAlgebra.groupScheme E (asFirstKind σ.overRationalFixedCenter)
local notation "L" => MonoidHom.ker (MonoidHom.rangeRestrict (ContinuousMonoidHom.toMonoidHom
  (σ.rationalNormMultiplierSliceMap b hσ)))

set_option maxHeartbeats 850000 in
/-- The kernel in the slice Weil factorization, over the adeles of the fixed field. -/
def normMultiplierSliceKernelSpecialUnitaryEquiv : L ≃ₜ* AdelicGroupPoints F U :=
  (σ.rationalNormMultiplierSliceKernelEquiv b hσ).symm.trans
    ((continuousMulEquivOfIso (σ.rationalSpecialUnitaryGroupSchemeIso b hσ)).trans
      (AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ F U))

set_option maxHeartbeats 850000 in
theorem map_rationalSliceSubgroup_normMultiplierSliceKernelSpecialUnitaryEquiv :
    (σ.rationalSliceSubgroup.subgroupOf L).map
      (σ.normMultiplierSliceKernelSpecialUnitaryEquiv b hσ).toMonoidHom =
        rationalSubgroup F U := by
  let e := σ.rationalNormMultiplierSliceKernelEquiv b hσ
  let e₁ := continuousMulEquivOfIso (σ.rationalSpecialUnitaryGroupSchemeIso b hσ)
  let e₂ := AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ F U
  calc
    _ = (((σ.rationalSliceSubgroup.subgroupOf L).map e.symm.toMonoidHom).map
          e₁.toMonoidHom).map e₂.toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    _ = _ := by
      have he := σ.map_rationalSubgroup_rationalNormMultiplierSliceKernelEquiv b hσ
      change (rationalSubgroup ℚ _).map e.toMonoidHom = _ at he
      rw [← he, subgroup_map_equiv_symm e]
      dsimp only [e₁, e₂]
      rw [map_rationalSubgroup_continuousMulEquivOfIso]
      exact AdelicWeilRestriction.map_rationalSubgroup ℚ F U

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => σ.hermitianTwist a ha
local notation "U'" => UnitaryAlgebra.groupScheme E
  (asFirstKind (AlgebraInvolution.adjoint σ.overRationalFixedCenter a ha))
local notation "L'" => MonoidHom.ker (MonoidHom.rangeRestrict (ContinuousMonoidHom.toMonoidHom
  (σ.rationalTwistNormMultiplierSliceMap b hσ a ha)))

set_option maxHeartbeats 850000 in
/-- The twisted slice kernel under the corresponding identification over the fixed field. -/
def twistNormMultiplierSliceKernelSpecialUnitaryEquiv : L' ≃ₜ* AdelicGroupPoints F U' :=
  (σ.rationalTwistNormMultiplierSliceKernelEquiv b hσ a ha).symm.trans
    ((continuousMulEquivOfIso (σ.rationalTwistSpecialUnitaryGroupSchemeIso b hσ a ha)).trans
      (AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ F U'))

set_option maxHeartbeats 850000 in
theorem map_rationalSliceSubgroup_twistNormMultiplierSliceKernelSpecialUnitaryEquiv :
    (rationalSliceSubgroup (τ) |>.subgroupOf L').map
      (σ.twistNormMultiplierSliceKernelSpecialUnitaryEquiv b hσ a ha).toMonoidHom =
        rationalSubgroup F U' := by
  let e := σ.rationalTwistNormMultiplierSliceKernelEquiv b hσ a ha
  let e₁ := continuousMulEquivOfIso (σ.rationalTwistSpecialUnitaryGroupSchemeIso b hσ a ha)
  let e₂ := AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ F U'
  calc
    _ = ((((τ).rationalSliceSubgroup.subgroupOf L').map e.symm.toMonoidHom).map
          e₁.toMonoidHom).map e₂.toMonoidHom := by
      rw [Subgroup.map_map, Subgroup.map_map]
      rfl
    _ = _ := by
      have he := σ.map_rationalSubgroup_rationalTwistNormMultiplierSliceKernelEquiv b hσ a ha
      change (rationalSubgroup ℚ _).map e.toMonoidHom = _ at he
      rw [← he, subgroup_map_equiv_symm e]
      dsimp only [e₁, e₂]
      rw [map_rationalSubgroup_continuousMulEquivOfIso]
      exact AdelicWeilRestriction.map_rationalSubgroup ℚ F U'

local notation "Γ" => σ.rationalSliceSubgroup
local notation "Γ'" => rationalSliceSubgroup (τ)
local notation "Δ" => σ.rationalNormMultiplierSubgroup hσ
local notation "T" => σ.rationalNormMultiplierNormOne hσ
local notation "p" => ContinuousMonoidHom.toMonoidHom (σ.rationalNormMultiplierSliceMap b hσ)
local notation "p'" => ContinuousMonoidHom.toMonoidHom
  (σ.rationalTwistNormMultiplierSliceMap b hσ a ha)
local notation "e" => σ.normMultiplierSliceKernelSpecialUnitaryEquiv b hσ
local notation "e'" => σ.twistNormMultiplierSliceKernelSpecialUnitaryEquiv b hσ a ha

set_option maxHeartbeats 1500000 in
/-- The two slice masses factor through the same torus quotient and the special
unitary quotients over the fixed field, with the transported Weil kernel Haar measures. -/
theorem rationalNormMultiplierSlice_covolume_specialUnitary_factorizations
    {m : Measure σ.SlicePoints} [m.IsHaarMeasure]
    {m' : Measure (τ).SlicePoints} [m'.IsHaarMeasure]
    {ν : Measure (LeftQuotient Γ)} {ν' : Measure (LeftQuotient Γ')}
    (hν : IsCompatible Γ m Measure.count ν) (hν' : IsCompatible Γ' m' Measure.count ν')
    (μD : Measure T) [μD.IsHaarMeasure] :
    ∃ νD : Measure (LeftQuotient Δ), IsCompatible Δ μD Measure.count νD ∧
      ∃ (w : OpenImageKernelWeilData p Γ m μD) (w' : OpenImageKernelWeilData p' Γ' m' μD)
        (νU : Measure (LeftQuotient (rationalSubgroup F U)))
        (νU' : Measure (LeftQuotient (rationalSubgroup F U'))),
        (w.kernelMeasure.map e).IsHaarMeasure ∧
        (w'.kernelMeasure.map e').IsHaarMeasure ∧
        IsCompatible (rationalSubgroup F U) (w.kernelMeasure.map e) Measure.count νU ∧
        IsCompatible (rationalSubgroup F U') (w'.kernelMeasure.map e') Measure.count νU' ∧
        ν Set.univ = νU Set.univ * νD Set.univ ∧
        ν' Set.univ = νU' Set.univ * νD Set.univ := by
  obtain ⟨νD, hνD, w, w', hmass, hmass'⟩ :=
    σ.rationalNormMultiplierSlice_covolume_factorizations b hσ a ha hν hν' μD
  let eU := e
  let eU' := e'
  have heU := σ.map_rationalSliceSubgroup_normMultiplierSliceKernelSpecialUnitaryEquiv b hσ
  have heU' := σ.map_rationalSliceSubgroup_twistNormMultiplierSliceKernelSpecialUnitaryEquiv
    b hσ a ha
  let qU := LeftCosetSpace.congrHomeomorph _ _ eU heU
  let qU' := LeftCosetSpace.congrHomeomorph _ _ eU' heU'
  let := w.kernelHaar
  let := w'.kernelHaar
  refine ⟨νD, hνD, w, w', w.rationalQuotientMeasure.map qU, w'.rationalQuotientMeasure.map qU',
    eU.isHaarMeasure_map _, eU'.isHaarMeasure_map _,
    isCompatible_map_count eU heU _ _ w.rationalCompatible,
    isCompatible_map_count eU' heU' _ _ w'.rationalCompatible, ?_, ?_⟩
  · rw [Measure.map_apply qU.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hmass
  · rw [Measure.map_apply qU'.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hmass'

end Langlands.Shimura.AlgebraInvolution

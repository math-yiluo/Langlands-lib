import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology

/-! # Restriction to the Harris norm-one Harish-Chandra pair -/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean.HarishChandraPair
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Pc" => harrisUnitaryStabilizerPair n I d
local notation "P" => D.archimedeanPair C
local notation "Pm" => harrisPair n I d
local notation "ιm" => harrisUnitaryPairInclusion n I d
local notation "φ" => D.complexLieChartEquiv C
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "σm" => harrisArchimedeanInvolution n I d

/-- The real matrix chart as an isomorphism of topological groups. -/
def harrisRealChartHomeomorph :
    D.rationalInvolution.Points ℝ ≃ₜ* HarrisRealGroup n I d := by
  letI : Module.Finite ℚ A := D.finite_rat
  letI : Module.Finite E A := Module.Finite.of_restrictScalars_finite ℚ E A
  letI : Fintype I := Fintype.ofFinite _
  letI : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  letI : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  letI : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
  let e := D.realMatrixEquiv C
  have hf : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact
    { toMulEquiv := C.realSimilitudesEquiv D.totallyRealBasis
      continuous_toFun := Continuous.subtype_mk
        (((hf.units_map e.toMonoidHom).comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        (((hb.units_map e.symm.toMonoidHom).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) _ }

/-- The complex Lie chart identifies the two compact Lie subalgebras. -/
theorem complexLieChartEquiv_mem_kAlgebra (X : D.complexLieAlgebra) :
    φ X ∈ (Pm).kAlgebra ↔ X ∈ (P).kAlgebra := by
  change φ X ∈ harrisKAlgebra n I d ↔ X ∈ D.complexArchimedeanCentralizerLie C
  rw [← D.complexLieChartEquiv_map_centralizer C]
  constructor
  · rintro ⟨Y, hY, he⟩
    exact (φ).injective he ▸ hY
  · exact fun h => ⟨X, h, rfl⟩

/-- The norm-one pair includes in the actual archimedean pair via the matrix chart. -/
def harrisNormOnePairInclusion : (Pc).RelativePairHom P where
  groupHom := (κ).symm.toMonoidHom.comp (ιm).groupHom
  lieHom := (φ).symm.toLieHom.comp (ιm).lieHom
  map_kAlgebra X hX := (complexLieChartEquiv_mem_kAlgebra D C _).mp
    (by simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply]
      using (ιm).map_kAlgebra X hX)
  map_ad k X := by
    apply (φ).injective
    simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.apply_symm_apply,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [D.complexLieChartEquiv_archimedeanAdjoint C, MulEquiv.apply_symm_apply,
      LieEquiv.apply_symm_apply]
    exact (ιm).map_ad k X

local notation "ι" => harrisNormOnePairInclusion D C

/-- In the actual pair, the inclusion of the norm-one stabilizer is continuous. -/
theorem continuous_actualUnitaryPairInclusion :
    Continuous (ι).groupHom := by
  apply continuous_induced_rng.mpr
  change Continuous (fun k : Kc =>
    (harrisRealChartHomeomorph D C).symm ((σm).unitaryInclusion k.val))
  exact (harrisRealChartHomeomorph D C).symm.continuous.comp
    (continuous_unitaryInclusion.comp continuous_subtype_val)

private theorem matrix_hasDerivAt_of_entries (f : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a b, HasDerivAt (fun t => f t a b) (X a b) 0) : HasDerivAt f X 0 := by
  let e := (Matrix.ofLinearEquiv ℝ (m := Fin n) (n := Fin n) (α := ℂ)).toContinuousLinearEquiv
  have he : HasDerivAt (fun t a b => f t a b) (fun a b => X a b) (0 : ℝ) :=
    hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (h a)
  exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he

/-- The norm-one matrix tangent relation maps to the actual tangent relation. -/
theorem isTangent_actualUnitaryPairInclusion {γ : ℝ → Kc} {X : HarrisUnitaryLieAlgebra n I}
    (hγ : (Pc).IsTangent γ X) :
    (P).IsTangent (fun t => (ι).groupHom (γ t)) ((ι).lieHom X) := by
  let : Fintype I := Fintype.ofFinite I
  change IsHarrisUnitaryTangent (fun t => (γ t).val) X at hγ
  have h₀ : γ 0 = 1 := Subtype.ext hγ.1
  have ht : (Pm).IsTangent (fun t => (ιm).groupHom (γ t)) ((ιm).lieHom X) := by
    change IsHarrisTangent n I d (fun t => (σm).unitaryInclusion (γ t).val)
      ((ιm).lieHom X)
    refine ⟨?_, ?_, hγ.2⟩
    · change (σm).unitaryInclusion (γ 0).val = 1
      rw [h₀]
      exact map_one (σm).unitaryInclusion
    · change HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 0
      exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
  have hr := harrisPair_isCompatible.tangent_mem_realForm _ _ ht
  change (ιm).lieHom X ∈ harrisRealForm n I d at hr
  rw [← D.complexLieChartEquiv_image_realForm C] at hr
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := hr
  change D.archimedeanTangent C (fun t => (ι).groupHom (γ t)) ((ι).lieHom X)
  refine ⟨?_, Y, ?_, fun ℓ => ?_⟩
  · change (ι).groupHom (γ 0) = 1
    rw [h₀, _root_.map_one]
  · change (φ).symm ((ιm).lieHom X) = (1 : ℂ) ⊗ₜ[ℝ] Y
    rw [← hY, LieEquiv.symm_apply_apply]
  · have hm : HasDerivAt (fun t => ((γ t).val.val : Mˣ).val)
        ((φ ((1 : ℂ) ⊗ₜ[ℝ] Y)).matrices) 0 := by
      rw [hY]
      exact hasDerivAt_pi.mpr fun i => matrix_hasDerivAt_of_entries _ _ (hγ.2 i)
    let e := D.realMatrixEquiv C
    let L : M →L[ℝ] ℝ := (ℓ ∘ₗ e.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
    have hd := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hm
    convert hd using 1
    · funext t
      rfl
    · rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
        HarrisLieAlgebra.matrices_mk]
      change ℓ (Y : ℝ ⊗[ℚ] A) = ℓ (e.symm (e (Y : ℝ ⊗[ℚ] A)))
      rw [AlgEquiv.symm_apply_apply]

variable {V : Type h} [AddCommGroup V] [Module ℂ V]

/-- Restriction of a module for the actual pair to the norm-one stabilizer and Lie algebra. -/
def HarrisNormOneGKRestrictionStatement
    (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  (P).IsGKModule ρ π → (Pc).IsGKModule (ρ.comp (ι).groupHom) (π.comp (ι).lieHom)

theorem harrisNormOneGKRestriction
    (ρ : Representation ℂ (D.archimedeanCentralizer C) V)
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    HarrisNormOneGKRestrictionStatement D C ρ π := by
  rintro ⟨hfin, hcont, htan, hcov⟩
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hγ x ℓ => ?_, fun k X x => ?_⟩
  · have hle : FiniteVectors.orbitSpan (ρ.comp (ι).groupHom) x ≤ FiniteVectors.orbitSpan ρ x := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact FiniteVectors.action_mem_orbitSpan ρ ((ι).groupHom k) x
    have : Module.Finite ℂ (FiniteVectors.orbitSpan ρ x) := hfin x
    exact Submodule.finiteDimensional_of_le hle
  · exact (hcont x ℓ).comp (continuous_actualUnitaryPairInclusion D C)
  · exact htan _ _ (isTangent_actualUnitaryPairInclusion D C hγ) x ℓ
  · change ρ ((ι).groupHom k) (π ((ι).lieHom X) x) =
      π ((ι).lieHom ((Pc).ad k X)) (ρ ((ι).groupHom k) x)
    rw [(ι).map_ad]
    exact hcov _ _ _

end Langlands.Shimura.KottwitzReal

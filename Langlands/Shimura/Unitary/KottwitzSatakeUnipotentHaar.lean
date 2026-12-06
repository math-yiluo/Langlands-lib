import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentTopology
import Langlands.HarmonicAnalysis.TriangularTranslationProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Haar measure in graded upper unipotent coordinates -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open scoped Classical TensorProduct NNReal ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.HarmonicAnalysis

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S] [CharZero S] [Module.Finite ℚ A]
variable [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e
local notation "Vd" => upperSkewDegree C e
set_option quotPrecheck false in
local notation "W" => (∀ d : Fin n, Vd d)
local notation "Φ" => upperUnipotentGradedHomeomorph C e hn f he

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R
private local instance : IsModuleTopology S R := ⟨rfl⟩
private local instance : IsTopologicalRing R := IsModuleTopology.isTopologicalRing S R
private local instance : T2Space R := (AlgebraInvolution.coordinateEquiv S
  (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space

private local instance : NontriviallyNormedField S := LocalGalois.localNormedField S
private local instance : CompleteSpace S := LocalGalois.localNormedField_complete S

private local instance : SecondCountableTopology S := GeneralLocalField.secondCountableTopology S

private local instance (d : Fin n) : LocallyCompactSpace (Vd d) :=
  LocallyCompactSpace.of_finiteDimensional_of_complete S (Vd d)

private local instance (d : Fin n) : SecondCountableTopology (Vd d) :=
  ((Module.finBasis S (Vd d)).equivFun.toContinuousLinearEquiv.toHomeomorph).secondCountableTopology

private local instance (d : Fin n) : MeasurableSpace (Vd d) := borel (Vd d)
private local instance (d : Fin n) : BorelSpace (Vd d) := ⟨rfl⟩
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

/-- Additive Haar measure on one skew superdiagonal of the tensor algebra. -/
def upperSkewDegreeHaar (d : Fin n) : Measure (Vd d) := addHaar

instance (d : Fin n) : IsAddHaarMeasure (upperSkewDegreeHaar C e d) := by
  unfold upperSkewDegreeHaar
  infer_instance

local notation "ν" => Measure.pi (upperSkewDegreeHaar C e)

/-- The product of additive Haar measures carried to the upper unipotent subgroup. -/
def upperUnipotentHaar : Measure U :=
  (ν).map (Φ).symm

theorem isHaarMeasure_upperUnipotentHaar :
    IsHaarMeasure (upperUnipotentHaar C e hn f he) := by
  have hΦs : Measurable (Φ).symm := (Φ).symm.continuous.measurable
  let μ := upperUnipotentHaar C e hn f he
  have : IsMulLeftInvariant μ := by
    constructor
    intro g
    let L : W → W := fun x => Φ (g * (Φ).symm x)
    have hL : Continuous L := (Φ).continuous.comp
      (continuous_const.mul (Φ).symm.continuous)
    have htr : MeasurePreserving L ν ν := by
      let a := upperUnipotentTranslationCorrection C e hn f he g
      have ha : Measurable a := (hL.sub continuous_id).measurable
      have hp := measurePreserving_finiteTriangularTranslation (upperSkewDegreeHaar C e)
        (fun d => d.val) a ha (upperUnipotentTranslationCorrection_dep C e hn f he g)
      convert hp using 1
      funext x d
      change L x d = L x d - x d + x d
      rw [sub_add_cancel]
    have hcomp : (fun x : U => g * x) ∘ (Φ).symm = (Φ).symm ∘ L := by
      funext v
      exact ((Φ).symm_apply_apply _).symm
    change ((ν).map (Φ).symm).map (fun x : U => g * x) = (ν).map (Φ).symm
    rw [Measure.map_map (measurable_const_mul g) hΦs, hcomp,
      ← Measure.map_map hΦs htr.measurable, htr.map_eq]
  have : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.map ν (Φ).symm
  have : IsOpenPosMeasure μ := (Φ).symm.continuous.isOpenPosMeasure_map (Φ).symm.surjective
  exact { }

end Langlands.Shimura.KottwitzLocal

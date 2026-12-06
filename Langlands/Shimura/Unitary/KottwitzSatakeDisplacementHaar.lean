import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentHaar

/-! # The Haar scaling of regular torus displacement -/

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
variable {S : Type uS} [Field S] [Algebra ℚ S] [Module.Finite ℚ A]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "U" => upperUnipotentGroup C e
local notation "Vd" => upperSkewDegree C e
set_option quotPrecheck false in
local notation "W" => (∀ d : Fin n, Vd d)

/-- Linear displacement on the product of the skew superdiagonal spaces. -/
def gradedUpperSkewDisplacementEquiv (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) : W ≃ₗ[S] W :=
  LinearEquiv.piCongrRight (upperSkewDegreeDisplacementEquiv C e t ht)

variable [CharZero S] [ValuativeRel S] [TopologicalSpace S] [IsNonarchimedeanLocalField S]
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

local notation "Φ" => upperUnipotentGradedHomeomorph C e hn f he

private local instance tensorTopology : TopologicalSpace R := moduleTopology S R
private local instance : IsModuleTopology S R := ⟨rfl⟩
private local instance : IsTopologicalRing R := IsModuleTopology.isTopologicalRing S R
private local instance : T2Space R := (AlgebraInvolution.coordinateEquiv S
  (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
private local instance : NontriviallyNormedField S := LocalGalois.localNormedField S
private local instance : CompleteSpace S := LocalGalois.localNormedField_complete S
private local instance : SecondCountableTopology S := GeneralLocalField.secondCountableTopology S

private local instance (d : Fin n) : IsModuleTopology S (Vd d) := isModuleTopologyOfFiniteDimensional
private local instance (d : Fin n) : LocallyCompactSpace (Vd d) :=
  LocallyCompactSpace.of_finiteDimensional_of_complete S (Vd d)
private local instance (d : Fin n) : SecondCountableTopology (Vd d) :=
  ((Module.finBasis S (Vd d)).equivFun.toContinuousLinearEquiv.toHomeomorph).secondCountableTopology

private local instance (d : Fin n) : MeasurableSpace (Vd d) := borel (Vd d)
private local instance (d : Fin n) : BorelSpace (Vd d) := ⟨rfl⟩
private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

local notation "ν" => Measure.pi (upperSkewDegreeHaar C e)
local notation "μ" => upperUnipotentHaar C e hn f he

/-- The regular torus commutator pushes Haar measure forward by the inverse
of the residue-normalized absolute value of the linear displacement determinant. -/
theorem map_upperUnipotentCommutator (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) :
    (μ).map (upperUnipotentCommutator C e t ht.diagonal) =
      (distribHaarChar S (LinearEquiv.det (gradedUpperSkewDisplacementEquiv C e t ht)))⁻¹ • μ := by
  let D := upperUnipotentCommutator C e t ht.diagonal
  let L := gradedUpperSkewDisplacementEquiv C e t ht
  let N : W → W := fun x => L.symm (Φ (D ((Φ).symm x)))
  have hD : Continuous D := by
    change Continuous (fun x : U => (⟨t⁻¹ * (x : G)⁻¹ * t * (x : G), _⟩ : U))
    exact (((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).mul
      continuous_subtype_val).subtype_mk _
  have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L.toLinearMap
  have hNs : Continuous N :=
    (IsModuleTopology.continuous_of_linearMap L.symm.toLinearMap).comp
      ((Φ).continuous.comp (hD.comp (Φ).symm.continuous))
  have hN : MeasurePreserving N ν ν := by
    let a := upperUnipotentDisplacementCorrection C e hn f he t ht
    have ha : Measurable a := (hNs.sub continuous_id).measurable
    have hp := measurePreserving_finiteTriangularTranslation (upperSkewDegreeHaar C e)
      (fun d => d.val) a ha (upperUnipotentDisplacementCorrection_dep C e hn f he t ht)
    convert hp using 1
    funext x d
    change N x d = N x d - x d + x d
    rw [sub_add_cancel]
  have hcomp : D ∘ (Φ).symm = (Φ).symm ∘ L ∘ N := by
    funext x
    simp [N]
  have hΦs : Measurable (Φ).symm := (Φ).symm.continuous.measurable
  have hmap := map_linearEquiv_addHaar ν L
  change ((ν).map (Φ).symm).map D =
    (distribHaarChar S (LinearEquiv.det L))⁻¹ • (ν).map (Φ).symm
  rw [Measure.map_map hD.measurable hΦs, hcomp,
    ← Measure.map_map hΦs (hL.measurable.comp hN.measurable),
    ← Measure.map_map hL.measurable hN.measurable, hN.map_eq, hmap,
    Measure.map_smul _ hΦs.aemeasurable]

end Langlands.Shimura.KottwitzLocal

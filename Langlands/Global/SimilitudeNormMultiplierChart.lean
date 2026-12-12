import Langlands.Algebra.ReducedNormFiniteChart
import Langlands.Global.SimilitudeRationalNormMultiplier
import Langlands.Shimura.Unitary.KottwitzChart

/-! # The norm-multiplier kernel in local matrix coordinates -/

noncomputable section

open NumberField (RingOfIntegers)
open Langlands.Global Langlands.ReducedNorm Langlands.Shimura
open Langlands.GroupScheme.SU3Root
open Langlands.Shimura.KottwitzUnramified Langlands.Global.AdelicFunctoriality
open scoped TensorProduct

set_option autoImplicit false
set_option maxRecDepth 4096

local notation "Qv" v:max => FiniteCompletion ℚ v

private local instance (priority := high) (v : FinitePlace ℚ) : Algebra ℚ (Qv v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (RingOfIntegers ℚ) ℚ v

namespace Langlands.CentralSimple.UnitaryPoints

variable {F E B : Type} [Field F] [Algebra ℚ F]
  [Field E] [NumberField E] [Algebra F E] [IsScalarTower ℚ F E]
  [Ring B] [Algebra ℚ B] [Algebra F B] [Algebra E B]
  [IsScalarTower ℚ F B] [IsScalarTower ℚ E B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]
  {v : FinitePlace ℚ} {n : ℕ}

local notation "S" => F ⊗[ℚ] Qv v
local notation "L" w:max => FiniteCompletion E (Subtype.val w)

/-- The centre in the norm target decomposes over the finite places of the centre
above the rational place. -/
def normCentreChart :
    E ⊗[F] S ≃+* (∀ w : FinitePlacesAbove E v, L w) :=
  (Algebra.TensorProduct.comm F E S).toRingEquiv.trans
    ((tensorEquiv ℚ F E (Qv v)).symm.toRingEquiv.trans
      ((Algebra.TensorProduct.comm ℚ (Qv v) E).toRingEquiv.trans
        (PlaceTensor.fieldTensorEquiv (K := E) v).toRingEquiv))

private theorem normCentreChart_tmul (r : Qv v) (a : E) (w : FinitePlacesAbove E v) :
    normCentreChart (F := F) (a ⊗ₜ[F] ((1 : F) ⊗ₜ[ℚ] r)) w =
      FiniteExtension.completionMap v w.1 r * algebraMap E (L w) a := by
  have h := tensorEquiv_tmul ℚ F E (Qv v) r a
  change (PlaceTensor.fieldTensorEquiv (K := E) v)
      ((Algebra.TensorProduct.comm ℚ (Qv v) E)
        ((tensorEquiv ℚ F E (Qv v)).symm
          ((Algebra.TensorProduct.comm F E S) (a ⊗ₜ[F] ((1 : F) ⊗ₜ[ℚ] r))))) w = _
  rw [Algebra.TensorProduct.comm_tmul, ← h, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.comm_tmul,
    PlaceTensor.fieldTensorEquiv_tmul]

private def normCentreComponent (w : FinitePlacesAbove E v) : E ⊗[F] S →ₐ[E] L w :=
  { (Pi.evalRingHom (fun w : FinitePlacesAbove E v => L w) w).comp
      (normCentreChart (F := F)).toRingHom with
    commutes' := fun a => by
      change normCentreChart (F := F) (a ⊗ₜ[F] (1 : S)) w = _
      rw [Algebra.TensorProduct.one_def, normCentreChart_tmul, map_one, one_mul] }

set_option maxHeartbeats 600000 in
private theorem relativeNorm_tower_eq_one_iff (φ : PlaceCharts E B v n) (x : (Qv v ⊗[ℚ] B)ˣ) :
    relativeNorm F E B S (Units.map (tensorEquiv ℚ F B (Qv v)).toMonoidHom x) = 1 ↔
      ∀ w, (chartEquiv φ x w).det = 1 := by
  let e := normCentreChart (F := F) (E := E) (v := v)
  let y := Units.map (tensorEquiv ℚ F B (Qv v)).toMonoidHom x
  have hcoord (w : FinitePlacesAbove E v) :
      e (relativeNorm F E B S y : E ⊗[F] S) w = (chartEquiv φ x w).det := by
    let π := normCentreComponent (F := F) w
    have hTensor (z : Qv v ⊗[ℚ] B) :
        Algebra.TensorProduct.map π (AlgHom.id E B)
            (tensorEquiv F E B S (tensorEquiv ℚ F B (Qv v) z)) =
          PlaceTensor.placeTensorEquiv (K := E) v B z w := by
      induction z using TensorProduct.inductionOn with
      | tmul r b =>
        rw [tensorEquiv_tmul, tensorEquiv_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, PlaceTensor.placeTensorEquiv_tmul]
        change normCentreChart (F := F) ((1 : E) ⊗ₜ[F] ((1 : F) ⊗ₜ[ℚ] r)) w ⊗ₜ[E] b = _
        rw [normCentreChart_tmul, map_one, mul_one]
      | add z t hz ht => simp only [map_add, Pi.add_apply, hz, ht]
    change π (relativeNorm F E B S y : E ⊗[F] S) =
      (φ w (PlaceTensor.placeTensorEquiv (K := E) v B x w)).det
    rw [relativeNorm_val, ← reducedNorm_naturality,
      show (y : S ⊗[F] B) = tensorEquiv ℚ F B (Qv v) (x : Qv v ⊗[ℚ] B) from rfl,
      hTensor, reducedNorm_eq_chart_det_fintype E B (φ w)]
  change relativeNorm F E B S y = 1 ↔ _
  rw [Units.ext_iff, ← e.injective.eq_iff, Units.val_one, map_one, funext_iff]
  exact forall_congr' fun w => by rw [hcoord]; rfl

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- In local splitting charts the kernel is cut out by multiplier one and a
determinant of one at every place of the centre above the rational place. -/
theorem mem_restrictedNormMultiplierMap_ker_iff_chart
    (σ : AlgebraInvolution ℚ B) (τ : AlgebraInvolution F B)
    (h : ∀ a : B, σ a = τ a)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (φ : PlaceCharts E B v n) (g : (σ.baseChange (Qv v)).similitudes) :
    g ∈ (restrictedNormMultiplierMap (Qv v) σ τ h hτ).ker ↔
      (σ.baseChange (Qv v)).multiplier g = 1 ∧
        ∀ w, (chartEquiv φ ((σ.baseChange (Qv v)).underlyingUnit g) w).det = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff]
  change (relativeNorm F E B S
    (Units.map (tensorEquiv ℚ F B (Qv v)).toMonoidHom g.1.1), g.1.2) = (1, 1) ↔ _
  rw [Prod.mk.injEq, and_comm, relativeNorm_tower_eq_one_iff]
  rfl

end Langlands.CentralSimple.UnitaryPoints

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple.UnitaryPoints
open scoped Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [IsSimpleRing B] [FiniteDimensional ℚ B]
  (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind) {v : FinitePlace ℚ} {n : ℕ}

private theorem scalarTowerRat (D A : Type) [CommRing D] [Ring A]
    [Algebra ℚ D] [Algebra D A] [Algebra ℚ A] : IsScalarTower ℚ D A :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

/-- The product matrix chart over a rational completion for the canonical
centre of the algebra. -/
abbrev rationalCenterChartEquiv (φ : PlaceCharts (RationalCenter B) B v n) :
    Qv v ⊗[ℚ] B ≃+* MatrixProduct (RationalCenter B) v n :=
  @chartEquiv (RationalCenter B) B _ _ _ _ _
    (@scalarTowerRat (RationalCenter B) B _ _ DivisionRing.toRatAlgebra _ _) v n φ

variable (φ : PlaceCharts (RationalCenter B) B v n)

/-- In split matrix coordinates the rational norm-multiplier kernel is given by
multiplier one and one determinant at each place of the centre. -/
theorem mem_rationalNormMultiplierMap_ker_iff_chart (g : (σ.baseChange (Qv v)).similitudes) :
    g ∈ (σ.rationalNormMultiplierMap hσ (Qv v)).ker ↔
      (σ.baseChange (Qv v)).multiplier g = 1 ∧
        ∀ w, (rationalCenterChartEquiv φ
          ((σ.baseChange (Qv v)).underlyingUnit g) w).det = 1 := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  let _ : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  exact @mem_restrictedNormMultiplierMap_ker_iff_chart σ.rationalFixedCenter (RationalCenter B) B
    _ _ _ _ _ (@scalarTowerRat σ.rationalFixedCenter (RationalCenter B) _ _ _ _ DivisionRing.toRatAlgebra)
    _ _ _ _ (scalarTowerRat σ.rationalFixedCenter B)
    (@scalarTowerRat (RationalCenter B) B _ _ DivisionRing.toRatAlgebra _ _)
    σ.rationalFixedCenterTower _ _ _ v n _ _
    σ σ.overRationalFixedCenter (fun _ => rfl) (σ.apply_center_eq_conjugation hσ) φ g

/-- The same determinant criterion applies to the twisted map into the common
norm-multiplier target. -/
theorem mem_rationalTwistNormMultiplierMap_ker_iff_chart (a : Bˣ) (ha : σ (a : B) = a)
    (g : ((σ.hermitianTwist a ha).baseChange (Qv v)).similitudes) :
    g ∈ (σ.rationalTwistNormMultiplierMap hσ (Qv v) a ha).ker ↔
      ((σ.hermitianTwist a ha).baseChange (Qv v)).multiplier g = 1 ∧
        ∀ w, (rationalCenterChartEquiv φ
          (((σ.hermitianTwist a ha).baseChange (Qv v)).underlyingUnit g) w).det = 1 := by
  let _ := σ.isQuadraticExtension_rationalFixedCenter hσ
  let _ : Algebra σ.rationalFixedCenter B := σ.rationalFixedCenterAlgebra
  exact @mem_restrictedNormMultiplierMap_ker_iff_chart σ.rationalFixedCenter (RationalCenter B) B
    _ _ _ _ _ (@scalarTowerRat σ.rationalFixedCenter (RationalCenter B) _ _ _ _ DivisionRing.toRatAlgebra)
    _ _ _ _ (scalarTowerRat σ.rationalFixedCenter B)
    (@scalarTowerRat (RationalCenter B) B _ _ DivisionRing.toRatAlgebra _ _)
    σ.rationalFixedCenterTower _ _ _ v n _ _
    (σ.hermitianTwist a ha)
    (σ.overRationalFixedCenter.adjoint a ha) (fun _ => rfl)
    (adjoint_apply_center _ _ _ (σ.apply_center_eq_conjugation hσ)) φ g

end Langlands.Shimura.AlgebraInvolution

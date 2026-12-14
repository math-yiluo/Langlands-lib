import Langlands.Shimura.Unitary.KottwitzBaseProduct
import Langlands.Shimura.Unitary.KottwitzChartCoefficients
import Langlands.Shimura.Unitary.KottwitzSplitChartExtension

/-! # The matrix chart over the Frobenius extension -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.BaseChange Langlands.BaseChange.Unitary Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped WithZero

namespace Langlands.Shimura.KottwitzLocal.RelativeCM
open KottwitzUnramified KottwitzDual
attribute [local instance] splitGeometricBaseAlgebra FrobeniusExtension.scalarAlgebra

universe u v t
variable {E : Type u} {K : Type v} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] {p l : ℕ} [Fact p.Prime]

local notation "P" => rationalPrimePlace p
local notation "V" => FinitePlacesAbove E P
local notation "W" => fun i : V => FinitePlacesAbove K (Subtype.val i)
local notation "Ev" => fun i : V => adicCompletion E (Subtype.val i)

attribute [local instance] cmCharZero cmValRel cmLocal
private local instance : CharZero (BaseField p) := Algebra.charZero_of_charZero ℚ _
private local instance : ValuativeRel (BaseField p) := FiniteCompletion.valuativeRel (rationalPrimePlace p)
private local instance : IsNonarchimedeanLocalField (BaseField p) :=
  FiniteCompletion.isNonarchimedeanLocalField (rationalPrimePlace p)
private local instance (G : PadicField.{t} p) : CharZero G.Carrier := Algebra.charZero_of_charZero (Padic p) _
private local instance : Algebra ℚ (BaseField p) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

attribute [local instance] liesOverPrime fibreTower
local notation "ChartPlaces" => FinitePlacesAbove K P
universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D
local notation "L" => D.scalarCoordinates.L
local notation "U" => D.field.Carrier
local notation "B" => fun w : ChartPlaces => adicCompletion K (Subtype.val w) ⊗[BaseField p] (U)

private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

/-- Read a matrix in field coordinates as a matrix at each original CM place. -/
def evaluateMatrix (i : V) : ((R).relative i).upper.unitary.R ≃+*
    ∀ w : W i, Matrix (Fin n) (Fin n) (B (cmLabel ⟨i,w⟩)) :=
  (((R).relative i).upper.unitary.matrixCoordinates.symm.trans
    (upperCoefficients i n hp D).mapMatrix).trans Matrix.piRingEquiv

/-- The extension chart grouped by the real-subfield places. -/
def upperMatrix : (U) ⊗[ℚ] A ≃+* ∀ i, ((R).relative i).upper.unitary.R :=
  (extensionChart c (U)).trans ((regroup E (fun w : ChartPlaces =>
    Matrix (Fin n) (Fin n) (B w))).trans
      (RingEquiv.piCongrRight fun i => (evaluateMatrix (n := n) hp D i).symm))

omit [NeZero n] in
theorem evaluate_upperMatrix (x : (U) ⊗[ℚ] A) (i : V) (w : W i) :
    evaluateMatrix (n := n) hp D i (upperMatrix c hp D x i) w =
      extensionChart c (U) x (cmLabel ⟨i,w⟩) := by
  let y := fun w : W i => extensionChart c (U) x (cmLabel ⟨i,w⟩)
  exact congrFun ((evaluateMatrix (n := n) hp D i).apply_symm_apply y) w

/-- A matrix entry in the product of coefficient fields. -/
def entry {r : ℕ} (T : UnramifiedUnitaryDatum r) (x : T.R) (j k : Fin r) : T.Coefficients :=
  fun w => x w j k

theorem upperMatrix_tmul (s : L) (a : A) (i : V) (j k : Fin n) :
    entry ((R).relative i).upper.unitary (upperMatrix c hp D (D.scalarEquiv s ⊗ₜ[ℚ] a) i) j k =
      pack i n hp D (entry (cmFibre i n hp)
        ((baseProduct c hp).matrix ((1 : BaseField p) ⊗ₜ[ℚ] a) i) j k ⊗ₜ[BaseField p] s) := by
  apply (upperCoefficients i n hp D).injective
  funext w
  refine Eq.trans ?_ (upperCoefficients_tmul i n hp D _ s w).symm
  exact (congrArg (fun m => m j k) (evaluate_upperMatrix c hp D (D.scalarEquiv s ⊗ₜ[ℚ] a) i w)).trans
    (extensionChart_tmul c (U) (D.scalarEquiv s) a (cmLabel ⟨i,w⟩) j k)

theorem entry_adjoint {r : ℕ} {S : Type*} [CommRing S] [TopologicalSpace S]
    (T : SimilitudeModel S r) (x : T.unitary.R) (j k : Fin r) :
    entry T.unitary (T.adjoint x) j k =
      T.unitary.coefficientConjugation (entry T.unitary x k.rev j.rev) :=
  funext fun w => T.involution_apply_apply x w j k

theorem upperMatrix_adjoint (x : (U) ⊗[ℚ] A) (i : V) :
    upperMatrix c hp D (σ.rationalInvolution.baseChange (U) x) i =
      ((R).relative i).upper.adjoint (upperMatrix c hp D x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul s a =>
    obtain ⟨s,rfl⟩ := D.scalarEquiv.surjective s
    rw [AlgebraInvolution.baseChange_tmul]
    funext w j k
    refine congrFun (show entry ((R).relative i).upper.unitary _ j k =
      entry ((R).relative i).upper.unitary _ j k from ?_) w
    rw [entry_adjoint, upperMatrix_tmul, upperMatrix_tmul]
    let y := (1 : BaseField p) ⊗ₜ[ℚ] a
    have h := (baseProduct c hp).adjoint y i
    unfold y at h
    rw [AlgebraInvolution.baseChange_tmul] at h
    rw [h, entry_adjoint (cmCoordinates i n hp).base]
    exact (pack_conjugation i n hp D _ s).symm

theorem upperMatrix_frobenius (x : (U) ⊗[ℚ] A) (i : V) :
    upperMatrix c hp D (AlgebraInvolution.changeCoefficients
      (D.frobenius.toAlgHom.restrictScalars ℚ) x) i =
      ((R).relative i).matrixAction (upperMatrix c hp D x i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul s a =>
    obtain ⟨s,rfl⟩ := D.scalarEquiv.surjective s
    rw [AlgebraInvolution.changeCoefficients_tmul]
    change upperMatrix c hp D (D.frobenius (D.scalarEquiv s) ⊗ₜ[ℚ] a) i = _
    rw [← D.scalarEquiv_generator]
    funext w j k
    exact congrFun ((upperMatrix_tmul c hp D (D.scalarGenerator s) a i j k).trans
      ((pack_action i n hp D _ s).symm.trans
        (congrArg ((R).relative i).coefficientAction (upperMatrix_tmul c hp D s a i j k).symm))) w

/-- Common extension scalars in the relative tensor algebras. -/
def diagonalExtension : (U) →+* ∀ i, ((R).relative i).extension.L :=
  RingHom.pi fun i => ((R).tensor i).toRingHom.comp
    ((Algebra.TensorProduct.includeRight : (L) →ₐ[BaseField p] (Ev i) ⊗[BaseField p] (L)).toRingHom.comp
      D.scalarEquiv.symm.toAlgHom.toRingHom)

theorem upperMatrix_central (x : U) (i : V) :
    upperMatrix c hp D (algebraMap (U) ((U) ⊗[ℚ] A) x) i =
      ((R).relative i).upper.scalarMatrix (diagonalExtension (E := E) (n := n) hp D x i) := by
  obtain ⟨s,rfl⟩ := D.scalarEquiv.surjective x
  have hd : diagonalExtension (E := E) (n := n) hp D (D.scalarEquiv s) i =
      (R).tensor i (1 ⊗ₜ[BaseField p] s) := by
    change (R).tensor i (1 ⊗ₜ[BaseField p] D.scalarEquiv.symm (D.scalarEquiv s)) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [hd, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  funext w j k
  refine (congrFun (upperMatrix_tmul c hp D s 1 i j k) w).trans ?_
  rw [SimilitudeModel.scalarMatrix_apply]
  have he : entry (cmFibre i n hp) ((baseProduct c hp).matrix
      ((1 : BaseField p) ⊗ₜ[ℚ] (1 : A)) i) j k = if j = k then 1 else 0 := by
    rw [← Algebra.TensorProduct.one_def, map_one]
    funext z
    change (1 : Matrix (Fin n) (Fin n) _ ) j k = _
    by_cases h : j = k <;> simp [Matrix.one_apply, h]
  rw [he]
  split_ifs
  · exact congrFun (pack_scalar i n hp D s) w
  · rw [TensorProduct.zero_tmul, map_zero]; rfl

/-- The extension ring chart with its adjoint and scalar identities. -/
def upperProduct : SimilitudeProduct (σ.rationalInvolution.baseChange (U))
    (fun i => ((R).relative i).upper) where
  matrix := upperMatrix c hp D
  scalar := diagonalExtension hp D
  adjoint := upperMatrix_adjoint c hp D
  central := upperMatrix_central c hp D

end Langlands.Shimura.KottwitzLocal.RelativeCM

import Langlands.Shimura.Unitary.KottwitzExtensionProduct
import Langlands.Shimura.Unitary.KottwitzIntegralDetection
import Langlands.Shimura.Unitary.KottwitzSplitChartNormFibre

/-! # Integral matrices over the extension in common multiplier coordinates -/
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
private local instance scalarTower : IsScalarTower ℚ (BaseField p) (U) :=
  IsScalarTower.of_algebraMap_eq' D.baseMap.comp_algebraMap.symm

attribute [local instance] completionModule FrobeniusExtension.upperScalarModule
  FrobeniusExtension.tensorReduced' FrobeniusExtension.tensorArtinian'

private local instance extensionTopology : TopologicalSpace (U) := D.localData.topology
private local instance extensionValuation : ValuativeRel (U) := D.localData.valuativeRel
private local instance extensionLocal : IsNonarchimedeanLocalField (U) := D.localData.localField

attribute [local instance] FrobeniusExtension.upperReduced FrobeniusExtension.upperArtinian
local notation "M" => fun i : V => UnramifiedUnitaryDatum.Coefficients (cmFibre i n hp)
local notation "N" => fun i : V => ((M) i) ⊗[BaseField p] (L)
local notation "B" => fun w : ChartPlaces => adicCompletion K (Subtype.val w) ⊗[BaseField p] (U)

private local instance artinianFactor (i : V) : IsArtinianRing ((N) i) :=
  D.upperArtinian (cmCoordinates i n hp)
private local instance reducedFactor (i : V) : IsReduced ((N) i) :=
  D.upperReduced (cmCoordinates i n hp)

/-- Rearrange the field entries into the tensor algebra at each CM completion. -/
def tensorEntries : (∀ i, ((R).relative i).upper.M) ≃+* ∀ w : ChartPlaces, (B) w :=
  (RingEquiv.piCongrRight fun i => upperCoefficients i n hp D).trans (regroup E (B)).symm

omit [NeZero n] in
theorem tensorEntries_apply (y : ∀ i, ((R).relative i).upper.M) (i : V) (w : W i) :
    tensorEntries (E := E) (n := n) hp D y (cmLabel ⟨i,w⟩) = upperCoefficients i n hp D (y i) w :=
  congrFun (congrFun ((regroup E (B)).apply_symm_apply
    (fun i => upperCoefficients i n hp D (y i))) i) w

omit [NeZero n] in
theorem tensorEntries_scalar (a : BaseField p) (q : ChartPlaces) :
    tensorEntries (E := E) (n := n) hp D
      (fun i w => algebraMap (BaseField p) (ChartFactors.FieldAt ((N) i) w) a) q =
        algebraMap (BaseField p) ((B) q) a := by
  obtain ⟨⟨i,w⟩,rfl⟩ := (cmLabel (E := E)).surjective q
  let z : ∀ v : V, ((R).relative v).upper.M := fun v =>
    pack v n hp D ((algebraMap (BaseField p) ((M) v) a) ⊗ₜ[BaseField p] (1 : L))
  refine (tensorEntries_apply (n := n) hp D z i w).trans ?_
  have h := upperCoefficients_tmul i n hp D (algebraMap (BaseField p) ((M) i) a) 1 w
  rw [map_one] at h
  exact h

variable [IsScalarTower E K A] {θ : ℂ →+* PadicAlgCl p}
  {c : UnramifiedChart σ (rationalPrimePlace p) n} (C : GeometricChart c θ)

/-- Evaluate a tensor coefficient using its geometric label and the extension embedding. -/
def tensorEvaluation (r : K →+* ℂ) : ((B) (harrisPlace p θ r)) →ₐ[BaseField p] PadicAlgCl p :=
  Algebra.TensorProduct.lift (placeAlgHom C (NeZero.pos n) r)
    { D.embedding.toRingHom with commutes' := fun s => D.embedding.commutes (baseFieldEquiv p s) }
    fun _ _ => Commute.all _ _

/-- The family of geometric evaluations on the product of upper coefficient fields. -/
def geometricEvaluation (r : K →+* ℂ) :
    (∀ i : V, ∀ w : ChartFactors.Index ((N) i), ChartFactors.FieldAt ((N) i) w) →ₐ[BaseField p]
      PadicAlgCl p where
  toRingHom := (tensorEvaluation D C r).toRingHom.comp
    ((Pi.evalRingHom (B) (harrisPlace p θ r)).comp (tensorEntries (E := E) (n := n) hp D).toRingHom)
  commutes' a := (congrArg (tensorEvaluation D C r) (tensorEntries_scalar (E := E) (n := n)
    hp D a (harrisPlace p θ r))).trans ((tensorEvaluation D C r).commutes a)

private theorem evaluation_matrix (r : K →+* ℂ) (x : (U) ⊗[ℚ] A) :
    (extensionChart c (U) x (harrisPlace p θ r)).map (tensorEvaluation D C r) =
      C.coordinatesOver (D.embedding.restrictScalars ℚ) x r := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    have h1 : C.coordinatesOver (D.embedding.restrictScalars ℚ)
        ((1 : U) ⊗ₜ[ℚ] a) = C.coordinates (AlgebraInvolution.changeCoefficients (baseEmbedding p)
            ((1 : BaseField p) ⊗ₜ[ℚ] a)) := by
      change C.coordinates (AlgebraInvolution.changeCoefficients _ _) = _
      rw [AlgebraInvolution.changeCoefficients_tmul, AlgebraInvolution.changeCoefficients_tmul,
        map_one, map_one]
    have hx : l ⊗ₜ[ℚ] a = l • ((1 : U) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    ext j k
    rw [Matrix.map_apply, extensionChart_tmul, tensorEvaluation, Algebra.TensorProduct.lift_tmul, hx,
      GeometricChart.coordinatesOver_smul, h1, Pi.smul_apply, C.extendsChart, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, mul_comm]
    rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply]
    rw [Matrix.map_add _ (map_add _), hx, hy]

theorem geometricEvaluation_entry (r : K →+* ℂ) (x : (U) ⊗[ℚ] A) (j k : Fin n) :
    geometricEvaluation hp D C r (fun i w => upperMatrix c hp D x i w j k) =
      C.coordinatesOver (D.embedding.restrictScalars ℚ) x r j k := by
  have h (q : ChartPlaces) : tensorEntries (E := E) (n := n) hp D
      (fun i w => upperMatrix c hp D x i w j k) q = extensionChart c (U) x q j k := by
    obtain ⟨⟨i,w⟩,rfl⟩ := (cmLabel (E := E)).surjective q
    rw [tensorEntries_apply]
    exact congrArg (fun m => m j k) (evaluate_upperMatrix c hp D x i w)
  exact (congrArg (tensorEvaluation D C r) (h (harrisPlace p θ r))).trans
    (congrArg (fun m => m j k) (evaluation_matrix D C r x))

theorem geometricEvaluation_injective : Function.Injective
    (fun y r => geometricEvaluation hp D C r y) := by
  intro x y he
  let f := fun (z : ∀ i : V, ((R).relative i).upper.M) =>
    (upperMatrix c hp D).symm (fun i w _ _ => z i w)
  have hf (z : ∀ i : V, ((R).relative i).upper.M) :
      upperMatrix c hp D (f z) = fun i w _ _ => z i w := (upperMatrix c hp D).apply_symm_apply _
  have h : f x = f y := by
    apply C.coordinatesOver_injective (D.embedding.restrictScalars ℚ)
    funext r j k
    rw [← geometricEvaluation_entry hp D C, ← geometricEvaluation_entry hp D C]
    rw [hf x, hf y]
    exact congrFun he r
  have hh := congrArg (upperMatrix c hp D) h
  rw [hf x, hf y] at hh
  exact funext fun i => funext fun w => congrArg (fun z => z i w 0 0) hh

theorem extension_order (x : (U) ⊗[ℚ] A) :
    x ∈ matrixOrder C (D.embedding.restrictScalars ℚ) ↔
      ∀ i, upperMatrix c hp D x i ∈ ((R).relative i).upper.unitary.order := by
  have h (j k : Fin n) :
      (∀ r, C.coordinatesOver (D.embedding.restrictScalars ℚ) x r j k ∈ geometricIntegers p) ↔
      ∀ i w, upperMatrix c hp D x i w j k ∈
        (((R).relative i).upper.unitary.localData w).Integers := by
    simp only [← geometricEvaluation_entry hp D C]
    exact chart_integral_iff (fun i => ChartFactors.FieldAt ((N) i))
      (geometricEvaluation hp D C) (geometricEvaluation_injective hp D C)
      (fun i w => upperMatrix c hp D x i w j k)
  exact ⟨fun hx i w j k => (h j k).mp (fun r => hx r j k) i w,
    fun hx r j k => (h j k).mpr (fun i w => hx i w j k) r⟩

variable [Module.Finite ℚ A]

theorem upperEquivalence_level (x : σ.rationalInvolution.Points (U)) :
    x ∈ integralLevel C (D.embedding.restrictScalars ℚ) ↔
      upperEquivalence c hp D x ∈ (R).chartLevelₑ .common := by
  change x.val.1.val ∈ matrixOrder C (D.embedding.restrictScalars ℚ) ∧
    (x.val.1⁻¹).val ∈ matrixOrder C (D.embedding.restrictScalars ℚ) ↔ _
  rw [extension_order hp D C, extension_order hp D C]
  exact ⟨fun hx i _ => ⟨hx.1 i,hx.2 i⟩,
    fun hx => ⟨fun i => (hx i trivial).1,fun i => (hx i trivial).2⟩⟩

end Langlands.Shimura.KottwitzLocal.RelativeCM

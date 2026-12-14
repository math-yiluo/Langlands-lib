import Langlands.Shimura.Unitary.KottwitzRelativeChart
import Langlands.Shimura.Unitary.KottwitzSimilitudeTopology
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries
import Langlands.BaseChange.Unitary.SimilitudeUnimodular

/-! # The matrix product over the rational completion -/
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
local notation "barₚ" => placeConj (E := E) P
local notation "L" => fun w : ChartPlaces => adicCompletion K (Subtype.val w)

/-- Rearrange the places of the CM field by their restrictions. -/
def regroup (E : Type u) [Field E] [NumberField E] [Algebra E K]
    (B : FinitePlacesAbove K (rationalPrimePlace p) → Type*) [∀ w, Ring (B w)] :
    (∀ w, B w) ≃+* ∀ i : FinitePlacesAbove E (rationalPrimePlace p),
      ∀ w : FinitePlacesAbove K i.1, B (cmLabel ⟨i,w⟩) :=
  (RingEquiv.piCongrLeft B (cmLabel (E := E))).symm.trans
    { toEquiv := Equiv.piCurry fun i w => B (cmLabel ⟨i,w⟩)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

universe a
variable {A : Type a} [Ring A] [Algebra K A] [Algebra E A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {σ : SecondKindInvolution E K A} {n : ℕ} [NeZero n]
    (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (hp : IsUnramifiedAt (rationalPrimePlace p) K) (D : FrobeniusExtension.{t} p l)

local notation "R" => chart E n hp D

/-- The coefficient maps specified by the chart are completed CM conjugation. -/
theorem chart_conjugation (w : ChartPlaces) :
    c.conj w = (completedConj (E := E) w).toRingHom := by
  let : DecidableEq ChartPlaces := Classical.decEq ChartPlaces
  apply RingHom.ext
  intro a
  change c.conj w a = completedConj (E := E) w a
  let t : ∀ v : ChartPlaces, L v := Function.update (fun _ => 0) (barₚ w) a
  let q := PlaceTensor.placeTensorEquiv (K := K) P A
  let y := q.symm (fun v => t v ⊗ₜ[K] (1 : A))
  let X := chartEquiv c.charts y
  have hy (v : ChartPlaces) : q y v = t v ⊗ₜ[K] (1 : A) :=
    congrFun (q.apply_symm_apply _) v
  have hX (v : ChartPlaces) : X v = algebraMap (L v) (Matrix (Fin n) (Fin n) (L v)) (t v) := by
    change c.charts v (q y v) = _
    rw [hy]
    exact (c.charts v).commutes (t v)
  have hY : transportedInvolution σ c.charts X w =
      algebraMap (L w) (Matrix (Fin n) (Fin n) (L w))
        (completedConj (E := E) w (t (barₚ w))) := by
    unfold transportedInvolution
    rw [show (chartEquiv c.charts).symm X = y from (chartEquiv c.charts).symm_apply_apply y]
    change c.charts w (q (σ.rationalInvolution.baseChange _ y) w) = _
    rw [placeTensorEquiv_involution, hy, tensorConj_tmul, AlgebraInvolution.apply_one]
    exact (c.charts w).commutes _
  let i : Fin n := 0
  have h := c.involution_eq X w i i
  rw [hY, hX] at h
  have ht : t (barₚ w) = a := Function.update_self _ _ _
  simpa [Matrix.algebraMap_matrix_apply, ht] using h.symm

/-- The similitude product coordinates before extension of scalars. -/
def baseProduct : SimilitudeProduct (σ.rationalInvolution.baseChange (BaseField p))
    (fun i : V => (cmCoordinates i n hp).base) where
  matrix := (chartEquiv c.charts).trans (regroup E (fun w : ChartPlaces => Matrix (Fin n) (Fin n) (L w)))
  scalar := RingHom.pi fun i : V => algebraMap (BaseField p) (Ev i)
  adjoint x i := by
    funext w j k
    let q := cmLabel (E := E) (K := K) (Sigma.mk i w)
    have h := c.involution_eq (chartEquiv c.charts x) q j k
    unfold transportedInvolution at h
    rw [RingEquiv.symm_apply_apply, chart_conjugation] at h
    let Y : (cmFibre i n hp).R := fun w => chartEquiv c.charts x (cmLabel ⟨i,w⟩)
    exact h.trans (((cmCoordinates i n hp).base.involution_apply_apply Y w j k).symm)
  central x i := by
    funext w j k
    let q := cmLabel (E := E) (K := K) (Sigma.mk i w)
    change chartEquiv c.charts (algebraMap (BaseField p) _ x) q j k =
      (cmCoordinates i n hp).base.scalarMatrix (algebraMap (BaseField p) (Ev i) x) w j k
    rw [chartEquiv_algebraMap, Matrix.algebraMap_matrix_apply, SimilitudeModel.scalarMatrix_apply]
    by_cases h : j = k
    · simp only [h, ite_true]
      exact IsScalarTower.algebraMap_apply (BaseField p) (Ev i) (w.1.adicCompletion K) x
    · simp [h]
      rfl

variable [Module.Finite ℚ A]

/-- The rational completion points in the common multiplier subgroup. -/
def baseEquivalence : LocalPoints σ P ≃ₜ* (R).J₀ .common := by
  let B := BaseField p ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology (BaseField p) B
  let : IsModuleTopology (BaseField p) B := ⟨rfl⟩
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing (BaseField p) B
  let : T2Space B := (AlgebraInvolution.coordinateEquiv (BaseField p)
    (Module.finBasis ℚ A)).toHomeomorph.isEmbedding.t2Space
  refine (baseProduct c hp).localEquivalence ((R).J₀ .common) ?_ ?_
  · intro x
    change (∃ s, (R).scalars₀ s = (R).ν₀ x) ↔ _
    exact exists_congr fun s => funext_iff
  · exact continuous_pi fun i => FiniteExtension.continuous_completionMap P i.1

theorem baseEquivalence_matrix (x : LocalPoints σ P) (i : V) (w : W i) :
    ((((R).relative i).base.matrixUnit ((baseEquivalence c hp D x).val i)).val w) =
      (pointUnit c.charts x).val (cmLabel ⟨i,w⟩) := rfl

theorem baseEquivalence_multiplier (x : LocalPoints σ P) :
    (R).ν₀ (baseEquivalence c hp D x).val = (R).scalars₀ x.val.2 := rfl

omit [IsTotallyComplex K] [IsTotallyReal E] [Algebra.IsQuadraticExtension E K] in
theorem forall_cmLabel (E : Type u) [Field E] [NumberField E] [Algebra E K]
    (Q : FinitePlacesAbove K (rationalPrimePlace p) → Prop) :
    (∀ q, Q q) ↔ ∀ i : FinitePlacesAbove E (rationalPrimePlace p),
      ∀ w : FinitePlacesAbove K i.1, Q (cmLabel ⟨i,w⟩) := by
  constructor
  · exact fun h i w => h _
  · intro h q
    obtain ⟨⟨i,w⟩,rfl⟩ := (cmLabel (E := E)).surjective q
    exact h i w

omit [NeZero n] in
theorem cm_integers (i : V) (w : W i) (x : w.1.adicCompletion K) :
    x ∈ ((cmFibre i n hp).localData w).Integers ↔ x ∈ w.1.adicCompletionIntegers K := by
  let : ValuativeRel (w.1.adicCompletion K) := FiniteCompletion.valuativeRel w.1
  change ValuativeRel.valuation (w.1.adicCompletion K) x ≤ 1 ↔ Valued.v x ≤ 1
  rw [← (ValuativeRel.valuation (w.1.adicCompletion K)).map_one,
    ← (Valued.v : Valuation (w.1.adicCompletion K) ℤᵐ⁰).map_one]
  exact (Valuation.vle_iff_le (ValuativeRel.valuation (w.1.adicCompletion K))).symm.trans
    (FiniteCompletion.valuativeRel_vle w.1 x 1)

theorem baseEquivalence_level (x : LocalPoints σ P) :
    x ∈ c.level ↔ baseEquivalence c hp D x ∈ (R).chartLevel₀ .common := by
  have h (y : MatrixProduct K P n) : y ∈ integralMatrices K P n ↔
      ∀ i : V, (fun w : W i => y (cmLabel ⟨i,w⟩)) ∈ (cmFibre i n hp).order := by
    rw [mem_integralMatrices, forall_cmLabel E]
    exact forall_congr' fun i => forall_congr' fun w => forall_congr' fun j =>
      forall_congr' fun k => (cm_integers (n := n) hp i w _).symm
  change (pointUnit c.charts x).val ∈ integralMatrices K P n ∧
      ((pointUnit c.charts x)⁻¹ : (MatrixProduct K P n)ˣ).val ∈ integralMatrices K P n ↔ _
  rw [h, h]
  exact ⟨fun hx i _ => ⟨hx.1 i,hx.2 i⟩,
    fun hx => ⟨fun i => (hx i trivial).1,fun i => (hx i trivial).2⟩⟩

theorem baseEquivalence_regular (x : LocalPoints σ P) :
    (∀ q, ((pointUnit c.charts x).val q).charpoly.Separable) ↔
      (R).IsRegular (baseEquivalence c hp D x).val :=
  forall_cmLabel E (fun q => ((pointUnit c.charts x).val q).charpoly.Separable)

end Langlands.Shimura.KottwitzLocal.RelativeCM

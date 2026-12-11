import Langlands.BaseChange.Unitary.SimilitudeFieldLevelTopology
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.KottwitzFixedPoint
import Langlands.LinearAlgebra.MatrixConjugacyDescent

/-! # Descent of conjugacy for unitary similitudes in the quadratic field case -/

noncomputable section

set_option autoImplicit false

open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (U : UnramifiedUnitaryDatum n)

/-- A ring homomorphism from the coefficient product to a field that does not vanish on the
idempotent of a factor factors through the projection onto that factor. -/
theorem exists_factor_of_single_ne_zero [DecidableEq U.W] {K : Type*} [Field K]
    (φ : U.Coefficients →+* K) (w : U.W) (hw : φ (Pi.single w 1) ≠ 0) :
    ∃ f : U.B w →+* K, ∀ y : U.Coefficients, φ y = f (y w) := by
  have h1 : φ (Pi.single w 1) = 1 := by
    apply mul_left_cancel₀ hw
    rw [mul_one, ← map_mul, ← Pi.single_mul, mul_one]
  let f : U.B w →+* K :=
    { toFun := fun b => φ (Pi.single w b)
      map_one' := h1
      map_mul' := fun a b => by
        rw [← map_mul, ← Pi.single_mul]
      map_zero' := by
        rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by
        rw [Pi.single_add, map_add] }
  refine ⟨f, fun y => ?_⟩
  have hy : y = Pi.single w (y w) + (1 - Pi.single w 1) * y := by
    funext v
    by_cases hv : v = w
    · subst hv
      simp
    · simp [hv]
  have hz : φ (1 - Pi.single w 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
  conv_lhs => rw [hy]
  rw [map_add, map_mul, hz, zero_mul, add_zero]
  rfl

/-- For a jointly faithful family of ring homomorphisms to fields, every factor idempotent
survives in some member of the family. -/
theorem exists_index_single_ne_zero [DecidableEq U.W] {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    (φ : ∀ i, U.Coefficients →+* K i) (hφ : ∀ y, (∀ i, φ i y = 0) → y = 0) (w : U.W) :
    ∃ i, φ i (Pi.single w 1) ≠ 0 := by
  by_contra! h
  have hw := congrFun (hφ _ h) w
  simp at hw

/-- Two linear units are conjugate as soon as their images under a jointly faithful family
of ring homomorphisms from the coefficient product to fields are conjugate. -/
theorem exists_conj_of_coefficientMaps {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)]
    (φ : ∀ i, U.Coefficients →+* K i) (hφ : ∀ y, (∀ i, φ i y = 0) → y = 0) (a b : U.H)
    (hab : ∀ i, ∃ Z : (Matrix (Fin n) (Fin n) (K i))ˣ,
      (φ i).mapMatrix (U.matrixCoordinates.symm (b : U.R)) * (Z : Matrix (Fin n) (Fin n) (K i)) =
        (Z : Matrix (Fin n) (Fin n) (K i)) *
          (φ i).mapMatrix (U.matrixCoordinates.symm (a : U.R))) :
    ∃ h : U.H, MulAut.conj h a = b := by
  classical
  have hw (w : U.W) : ∃ W : (Matrix (Fin n) (Fin n) (U.B w))ˣ,
      (b : U.R) w * (W : Matrix (Fin n) (Fin n) (U.B w)) =
        (W : Matrix (Fin n) (Fin n) (U.B w)) * (a : U.R) w := by
    obtain ⟨i, hi⟩ := U.exists_index_single_ne_zero φ hφ w
    obtain ⟨f, hf⟩ := U.exists_factor_of_single_ne_zero (φ i) w hi
    obtain ⟨Z, hZ⟩ := hab i
    have hmap (c : U.H) :
        (φ i).mapMatrix (U.matrixCoordinates.symm (c : U.R)) = ((c : U.R) w).map f := by
      ext k l
      exact hf _
    rw [hmap, hmap] at hZ
    exact Langlands.LinearAlgebra.exists_units_intertwiner_of_map f Z hZ
  choose W hW using hw
  refine ⟨MulEquiv.piUnits.symm W, Units.ext ?_⟩
  funext w
  have hinv : ((W w : Matrix (Fin n) (Fin n) (U.B w))) *
      (((W w)⁻¹ : (Matrix (Fin n) (Fin n) (U.B w))ˣ) : Matrix (Fin n) (Fin n) (U.B w)) = 1 :=
    Units.mul_inv _
  change (W w : Matrix (Fin n) (Fin n) (U.B w)) * (a : U.R) w *
      (((W w)⁻¹ : (Matrix (Fin n) (Fin n) (U.B w))ˣ) : Matrix (Fin n) (Fin n) (U.B w)) =
    (b : U.R) w
  rw [← hW w, mul_assoc, hinv, mul_one]

end UnramifiedUnitaryDatum

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- Conjugacy of base-changed linear units descends to the base linear group. -/
theorem exists_conj_of_ambientExtend {a b : D.base.H} {h : D.upper.H}
    (hh : MulAut.conj h (D.ambientExtend a) = D.ambientExtend b) :
    ∃ g : D.base.H, MulAut.conj g a = b := by
  have hinj : Function.Injective D.coefficientExtend := D.coefficientExtend_closed.injective
  refine D.base.unitary.exists_conj_of_coefficientMaps (K := D.upper.unitary.B)
    (fun w => (Pi.evalRingHom D.upper.unitary.B w).comp D.coefficientExtend)
    (fun y hy => (injective_iff_map_eq_zero _).mp hinj y (funext hy)) a b fun w => ?_
  refine ⟨MulEquiv.piUnits h w, ?_⟩
  have hcomm : D.ambientExtend b * h = h * D.ambientExtend a := by
    rw [← hh, MulAut.conj_apply, inv_mul_cancel_right]
  exact congrFun (congrArg Units.val hcomm) w

/-- A norm relation is unchanged when the base element is replaced by a stable conjugate. -/
theorem isNormOf_of_isStablyConjugate [NeZero n] {γ x : D.base.G} {δ : D.upper.G}
    (hx : D.base.IsStablyConjugate γ x) (hδ : D.IsNormOf x δ) : D.IsNormOf γ δ := by
  obtain ⟨hμ, p, hp⟩ := hx
  obtain ⟨hν, q, hq⟩ := hδ
  refine ⟨hμ.trans hν, q * D.ambientExtend p, ?_⟩
  rw [← hq, D.baseChange_matrixUnit, D.baseChange_matrixUnit, ← hp, map_mul, MulAut.mul_apply]
  congr 1
  simp only [MulAut.conj_apply, map_mul, map_inv]

/-- Two base elements of which the same element is a norm are stably conjugate. -/
theorem isStablyConjugate_of_isNormOf [NeZero n] {γ x : D.base.G} {δ : D.upper.G}
    (hγ : D.IsNormOf γ δ) (hx : D.IsNormOf x δ) : D.base.IsStablyConjugate γ x := by
  obtain ⟨hμ, p, hp⟩ := hγ
  obtain ⟨hν, q, hq⟩ := hx
  refine ⟨hμ.trans hν.symm, D.exists_conj_of_ambientExtend (h := q⁻¹ * p) ?_⟩
  rw [← D.baseChange_matrixUnit, ← D.baseChange_matrixUnit]
  apply (MulAut.conj q).injective
  rw [hq, ← hp]
  simp only [MulAut.conj_apply]
  group

end UnramifiedSimilitudeDatum

section Completed

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- Similitude pairs as a monoid homomorphism. -/
def similitudePairHom : CompletedSimilitudeAmbient F n →*
    Matrix (Fin n) (Fin n) (FractionRing (Integers F)) ×
      Matrix (Fin n) (Fin n) (FractionRing (Integers F)) where
  toFun := similitudePair F n
  map_one' := similitudePair_one F n
  map_mul' := similitudePair_mul F n

end Completed

namespace UnramifiedSimilitudeDatum.FieldCompletedCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {D : UnramifiedSimilitudeDatum F n}
  (P : D.FieldCompletedCoordinates)

/-- The completed coordinates and the completed conjugate coordinates of the extended
coefficients. -/
def coordFamily : Fin (P.k + 1) × Bool → D.upper.M →+* FractionRing (Integers F)
  | (r, false) => P.coord r
  | (r, true) => (P.coord r).comp D.upper.unitary.coefficientConjugation.toRingHom

theorem coordFamily_faithful (y : D.upper.M) (hy : ∀ i, P.coordFamily i y = 0) : y = 0 :=
  P.eq_zero y fun r => ⟨hy (r, false), hy (r, true)⟩

/-- If the completed coordinates of two extended similitudes are conjugate, the multipliers
agree and the matrices are conjugate in the extended linear group. -/
theorem multiplier_eq_and_exists_conj_of_conj [IsDomain (Integers F)] {g g' : D.upper.G}
    {c : Fin (P.k + 1) → CompletedSimilitudeAmbient F n}
    (hc : P.groupMap g' = c * P.groupMap g * c⁻¹) :
    D.upper.multiplier g' = D.upper.multiplier g ∧
      ∃ h : D.upper.H, MulAut.conj h (D.upper.matrixUnit g) = D.upper.matrixUnit g' := by
  have hr (r : Fin (P.k + 1)) : P.groupMap g' r = c r * P.groupMap g r * (c r)⁻¹ :=
    congrFun hc r
  refine ⟨Units.ext (P.scalar_eq_of_coord fun r => ?_), ?_⟩
  · rw [← P.groupMap_snd_val g' r, ← P.groupMap_snd_val g r, hr r]
    simp only [Prod.snd_mul, Prod.snd_inv]
    rw [mul_comm (c r).2, mul_inv_cancel_right]
  · refine D.upper.unitary.exists_conj_of_coefficientMaps
      (ι := Fin (P.k + 1) × Bool) (K := fun _ => FractionRing (Integers F)) P.coordFamily P.coordFamily_faithful
      _ _ fun i => ?_
    obtain ⟨r, t⟩ := i
    have hm (g₀ : D.upper.G) :
        P.matrixPair r (D.upper.unitary.matrixCoordinates.symm
          (D.upper.matrixUnit g₀ : D.upper.unitary.R)) =
        similitudePairHom F n (P.groupMap g₀ r) := P.matrixPair_matrixUnit g₀ r
    have hcomm : similitudePairHom F n (P.groupMap g' r) * similitudePairHom F n (c r) =
        similitudePairHom F n (c r) * similitudePairHom F n (P.groupMap g r) := by
      rw [← map_mul, ← map_mul, hr r, inv_mul_cancel_right]
    rw [← hm, ← hm] at hcomm
    cases t
    · exact ⟨Units.map ((MonoidHom.fst _ _).comp (similitudePairHom F n)) (toUnits (c r)),
        congrArg Prod.fst hcomm⟩
    · exact ⟨Units.map ((MonoidHom.snd _ _).comp (similitudePairHom F n)) (toUnits (c r)),
        congrArg Prod.snd hcomm⟩

/-- Conjugacy of completed coordinates of a norm and of a base-changed element gives the
norm relation. -/
theorem isNormOf_of_conj [IsDomain (Integers F)] [NeZero n] {x : D.base.G} {δ : D.upper.G}
    {c : Fin (P.k + 1) → CompletedSimilitudeAmbient F n}
    (hc : P.groupMap (D.norm δ) = c * P.groupMap (D.baseChange x) * c⁻¹) :
    D.IsNormOf x δ := by
  obtain ⟨hν, h⟩ := P.multiplier_eq_and_exists_conj_of_conj hc
  refine ⟨?_, h⟩
  have : Nontrivial D.extension.L := ((P.coord 0).comp D.upper.scalar).domain_nontrivial
  apply Units.map_injective (f := (algebraMap F D.extension.L).toMonoidHom)
    (algebraMap F D.extension.L).injective
  rw [← D.norm_multiplier, hν]
  rfl

section Topology

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
private local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

/-- A witness of Kottwitz's correspondence between the completed images of a base element
and of an extended element makes the base element a norm of the extended one. -/
theorem isNormOf_of_correspondsThrough [NeZero n] {x : D.base.G} {δ : D.upper.G}
    {c : Fin (P.k + 1) → CompletedSimilitudeAmbient F n}
    (hc : P.level.correspondsThrough P.twist (P.baseEquiv x) (P.upperEquiv δ) c) :
    D.IsNormOf x δ := by
  have hn := ((kottwitzFixedPointCorrespondence P.level P.twist).1 _ _ c hc).1
  rw [P.upperEquiv_norm, P.upperEquiv_val, P.baseEquiv_val] at hn
  exact P.isNormOf_of_conj hn

end Topology

end UnramifiedSimilitudeDatum.FieldCompletedCoordinates

end Langlands.BaseChange.Unitary

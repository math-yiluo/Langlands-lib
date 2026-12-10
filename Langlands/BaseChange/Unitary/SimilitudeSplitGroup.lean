import Langlands.BaseChange.Unitary.SimilitudeSatake
import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.Unitary.SimilitudeSplitScalarExtension
import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Mathlib.LinearAlgebra.Matrix.Permutation

open private adjoint_apply from Langlands.BaseChange.Unitary.SimilitudeSatake

/-! # The general linear and multiplier coordinates of split similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Topology

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel S n)

namespace SplitCoefficients

variable {C} (P : C.SplitCoefficients)

local notation "Q" => Matrix (Fin n) (Fin n) S

/-- Split each entry of the ambient matrix into its two scalar coordinates. -/
def matrixEquiv : C.unitary.R ≃+* Q × Q := by
  let f : C.unitary.R →+* Q × Q :=
    ((RingHom.fst S S).mapMatrix.prod (RingHom.snd S S).mapMatrix).comp
      (P.ringEquiv.mapMatrix.toRingHom.comp C.unitary.matrixCoordinates.symm.toRingHom)
  refine {
    toFun := f
    invFun := fun p => C.unitary.matrixCoordinates
      (Matrix.of fun i j => P.ringEquiv.symm (p.1 i j, p.2 i j))
    left_inv := ?_
    right_inv := ?_
    map_mul' := map_mul f
    map_add' := map_add f }
  · intro x
    apply C.unitary.matrixCoordinates.symm.injective
    rw [C.unitary.matrixCoordinates.symm_apply_apply]
    exact Matrix.ext fun i j => P.ringEquiv.symm_apply_apply _
  · intro p
    apply Prod.ext
    · ext i j
      exact congrArg Prod.fst (P.ringEquiv.apply_symm_apply (p.1 i j, p.2 i j))
    · ext i j
      exact congrArg Prod.snd (P.ringEquiv.apply_symm_apply (p.1 i j, p.2 i j))

theorem matrixEquiv_fst_apply (x : C.unitary.R) (i j : Fin n) :
    (P.matrixEquiv x).1 i j = (P.ringEquiv (fun w => x w i j)).1 := rfl

theorem matrixEquiv_snd_apply (x : C.unitary.R) (i j : Fin n) :
    (P.matrixEquiv x).2 i j = (P.ringEquiv (fun w => x w i j)).2 := rfl

/-- Transpose across the antidiagonal. -/
def antidiagonalTranspose (a : Q) : Q := Matrix.of fun i j => a j.rev i.rev

omit [TopologicalSpace S] in
@[simp] theorem antidiagonalTranspose_one :
    antidiagonalTranspose (1 : Q) = 1 := by
  ext i j
  change (1 : Q) j.rev i.rev = (1 : Q) i j
  simp [Matrix.one_apply, eq_comm]

theorem matrixEquiv_adjoint (x : C.unitary.R) :
    P.matrixEquiv (C.adjoint x) =
      (antidiagonalTranspose (P.matrixEquiv x).2, antidiagonalTranspose (P.matrixEquiv x).1) := by
  have h (i j : Fin n) : (fun w => C.adjoint x w i j) =
      C.unitary.coefficientConjugation (fun w => x w j.rev i.rev) :=
    funext fun w => adjoint_apply C x w i j
  apply Prod.ext
  · ext i j
    exact congrArg Prod.fst ((congrArg P.ringEquiv (h i j)).trans (P.conjugation_apply _))
  · ext i j
    exact congrArg Prod.snd ((congrArg P.ringEquiv (h i j)).trans (P.conjugation_apply _))

/-- The two matrix coordinates give the product topology. -/
def matrixHomeomorph : C.unitary.R ≃ₜ Q × Q where
  toEquiv := P.matrixEquiv.toEquiv
  continuous_toFun := by
    have h (i j : Fin n) : Continuous (fun x : C.unitary.R =>
        P.homeomorph (C.unitary.matrixCoordinates.symm x i j)) :=
      P.homeomorph.continuous.comp ((continuous_apply j).comp
        ((continuous_apply i).comp C.unitary.matrixCoordinatesHomeomorph.symm.continuous))
    apply Continuous.prodMk
    · exact continuous_matrix fun i j => continuous_fst.comp (h i j)
    · exact continuous_matrix fun i j => continuous_snd.comp (h i j)
  continuous_invFun := by
    apply C.unitary.matrixCoordinatesHomeomorph.continuous.comp
    refine continuous_matrix fun i j => P.homeomorph.symm.continuous.comp ?_
    exact (continuous_fst.matrix_elem i j).prodMk (continuous_snd.matrix_elem i j)

private def matrixSplitting : AlgebraInvolution.CentralExchangeSplitting C.adjoint Q where
  idempotent := P.matrixEquiv.symm (1, 0)
  idempotent_mul_self := by
    apply P.matrixEquiv.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  idempotent_mul_comm x := by
    apply P.matrixEquiv.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  involution_idempotent := by
    apply P.matrixEquiv.injective
    rw [P.matrixEquiv_adjoint, map_sub, map_one, P.matrixEquiv.apply_symm_apply]
    apply Prod.ext
    · change antidiagonalTranspose (0 : Q) = 1 - 1
      rw [sub_self]
      rfl
    · change antidiagonalTranspose (1 : Q) = 1 - 0
      simp
  projection := (RingHom.fst Q Q).comp P.matrixEquiv.toRingHom
  lift x := P.matrixEquiv.symm (x, 0)
  lift_mul x y := by
    apply P.matrixEquiv.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp
  projection_lift x := congrArg Prod.fst (P.matrixEquiv.apply_symm_apply (x, 0))
  lift_projection x := by
    apply P.matrixEquiv.injective
    simp only [map_mul, RingEquiv.apply_symm_apply]
    apply Prod.ext <;> simp

/-- Project the ambient matrix unit to the first general linear factor. -/
def ambientProjection : C.H →* Qˣ := Units.map P.matrixSplitting.projection.toMonoidHom

theorem ambientProjection_val_apply (x : C.H) (i j : Fin n) :
    (P.ambientProjection x).val i j = (P.ringEquiv (fun w => x.val w i j)).1 := rfl

/-- Split similitudes are a general linear group times the multiplier group. -/
def groupEquiv : C.G ≃ₜ* Qˣ × Sˣ where
  toMulEquiv := P.matrixSplitting.similitudesEquiv
  continuous_toFun := by
    have hproj : Continuous P.matrixSplitting.projection :=
      continuous_fst.comp P.matrixHomeomorph.continuous
    exact ((hproj.units_map _).comp C.continuous_matrixUnit).prodMk
      (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    have hlift : Continuous P.matrixSplitting.lift :=
      P.matrixHomeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hscalar : Continuous C.scalarMatrix := by
      refine continuous_pi fun w => continuous_matrix fun i j => ?_
      have hs : Continuous (fun s : S => C.scalar s w) :=
        (continuous_apply w).comp C.scalar_closedEmbedding.continuous
      by_cases h : i = j
      · simpa [C.scalarMatrix_apply, h] using hs
      · simpa [C.scalarMatrix_apply, h] using
          (continuous_const : Continuous fun _ : S => (0 : C.unitary.B w))
    have hvalue {a b : Qˣ × Sˣ → Q} {s : Qˣ × Sˣ → S}
        (ha : Continuous a) (hb : Continuous b) (hs : Continuous s) :
        Continuous (fun t => P.matrixSplitting.lift (a t) +
          C.scalarMatrix (s t) * C.adjoint (P.matrixSplitting.lift (b t))) :=
      (hlift.comp ha).add ((hscalar.comp hs).mul
        (C.unitary.continuous_involution.comp (hlift.comp hb)))
    apply Continuous.subtype_mk
    have hu : Continuous (fun p : Qˣ × Sˣ => P.matrixSplitting.liftUnit p.1 p.2) := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact hvalue (Units.continuous_val.comp continuous_fst)
          (Units.continuous_coe_inv.comp continuous_fst)
          (Units.continuous_val.comp continuous_snd)
      · exact hvalue (Units.continuous_coe_inv.comp continuous_fst)
          (Units.continuous_val.comp continuous_fst)
          (Units.continuous_coe_inv.comp continuous_snd)
    exact hu.prodMk continuous_snd

@[simp] theorem groupEquiv_fst (g : C.G) :
    (P.groupEquiv g).1 = P.ambientProjection (C.matrixUnit g) := rfl

@[simp] theorem groupEquiv_snd (g : C.G) :
    (P.groupEquiv g).2 = C.multiplier g := rfl

theorem ambientProjection_surjective : Function.Surjective P.ambientProjection := by
  intro a
  exact ⟨C.matrixUnit (P.groupEquiv.symm (a, 1)),
    congrArg Prod.fst (P.groupEquiv.apply_symm_apply (a, 1))⟩

end SplitCoefficients

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)
  (P : D.base.SplitCoefficients)

theorem splitGroupEquiv_baseChange (g : D.base.G) :
    (D.upperSplitCoefficients P).groupEquiv (D.baseChange g) =
      (P.groupEquiv g).map (Units.map (algebraMap F D.extension.L).mapMatrix.toMonoidHom)
        (Units.map (algebraMap F D.extension.L).toMonoidHom) := by
  apply Prod.ext
  · apply Units.ext
    refine Matrix.ext fun i j => ?_
    rw [SimilitudeModel.SplitCoefficients.groupEquiv_fst, D.baseChange_matrixUnit]
    change ((D.upperSplitCoefficients P).ambientProjection _).val i j = _
    rw [SimilitudeModel.SplitCoefficients.ambientProjection_val_apply]
    exact congrArg Prod.fst (D.upperSplitCoefficients_extend P
      (fun w => (D.base.matrixUnit g).val w i j))
  · rfl

theorem splitGroupEquiv_action [NeZero n] (g : D.upper.G) :
    (D.upperSplitCoefficients P).groupEquiv (D.action g) =
      ((D.upperSplitCoefficients P).groupEquiv g).map
        (Units.map D.generator.toRingEquiv.mapMatrix.toMonoidHom)
        (Units.map D.generator.toRingHom.toMonoidHom) := by
  apply Prod.ext
  · apply Units.ext
    refine Matrix.ext fun i j => ?_
    rw [SimilitudeModel.SplitCoefficients.groupEquiv_fst, D.action_matrixUnit]
    change ((D.upperSplitCoefficients P).ambientProjection _).val i j = _
    rw [SimilitudeModel.SplitCoefficients.ambientProjection_val_apply]
    exact congrArg Prod.fst (D.upperSplitCoefficients_action P
      (fun w => (D.upper.matrixUnit g).val w i j))
  · exact D.action_multiplier g

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary

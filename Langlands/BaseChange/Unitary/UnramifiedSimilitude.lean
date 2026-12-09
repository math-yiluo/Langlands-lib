import Langlands.BaseChange.Unitary.UnramifiedUnitaryDatum
import Langlands.BaseChange.CyclicAlgebraDeterminant
import Langlands.Shimura.Unitary.Similitude
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Local matrix models for unramified unitary similitudes -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Topology
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

universe u v w z a b r

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

/-- The product of the coefficient fields of the matrix model. -/
abbrev Coefficients := ∀ w, D.B w

/-- Conjugation of the coefficient algebra, including its permutation of the factors. -/
def coefficientConjugation : D.Coefficients ≃+* D.Coefficients where
  toFun x w := D.c w (x (D.bar w))
  invFun x w := D.c w (x (D.bar w))
  left_inv x := funext (D.c_involutive x)
  right_inv x := funext (D.c_involutive x)
  map_add' x y := funext fun w => map_add (D.c w) (x (D.bar w)) (y (D.bar w))
  map_mul' x y := funext fun w => map_mul (D.c w) (x (D.bar w)) (y (D.bar w))

/-- Matrices over the coefficient product in the existing unitary coordinates. -/
def matrixCoordinates : Matrix (Fin n) (Fin n) D.Coefficients ≃+* D.R := Matrix.piRingEquiv

/-- The matrix and product topologies agree in the coefficient coordinates. -/
def matrixCoordinatesHomeomorph : Matrix (Fin n) (Fin n) D.Coefficients ≃ₜ D.R where
  toEquiv := D.matrixCoordinates.toEquiv
  continuous_toFun := continuous_pi fun k => continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply k))

/-- Change coefficients of a matrix product. -/
def mapCoefficients (E : UnramifiedUnitaryDatum.{z, w} n)
    (f : D.Coefficients →+* E.Coefficients) : D.R →+* E.R :=
  E.matrixCoordinates.toRingHom.comp
    (f.mapMatrix.comp D.matrixCoordinates.symm.toRingHom)

@[simp] theorem mapCoefficients_apply (E : UnramifiedUnitaryDatum.{z, w} n)
    (f : D.Coefficients →+* E.Coefficients) (A : D.R) (k : E.W) (i j : Fin n) :
    D.mapCoefficients E f A k i j = f (fun w => A w i j) k := rfl

theorem isClosedEmbedding_mapCoefficients (E : UnramifiedUnitaryDatum.{z, w} n)
    (f : D.Coefficients →+* E.Coefficients) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (D.mapCoefficients E f) := by
  exact E.matrixCoordinatesHomeomorph.isClosedEmbedding.comp
    ((IsClosedEmbedding.piMap fun _ : Fin n => IsClosedEmbedding.piMap fun _ : Fin n => hf).comp
      D.matrixCoordinatesHomeomorph.symm.isClosedEmbedding)

end UnramifiedUnitaryDatum

/-- Standard antidiagonal unitary matrix coordinates over the multiplier algebra `S`. -/
structure SimilitudeModel (S : Type r) [CommRing S] [TopologicalSpace S] (n : ℕ) where
  unitary : UnramifiedUnitaryDatum.{u, v} n
  scalar : S →+* unitary.Coefficients
  scalar_closedEmbedding : IsClosedEmbedding scalar
  fixedCoefficients (x : unitary.Coefficients) :
    unitary.coefficientConjugation x = x ↔ x ∈ Set.range scalar
  standardForm (w : unitary.W) (i j : Fin n) :
    ((unitary.J w).val i j : unitary.B w) = if i.rev = j then 1 else 0

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- The coefficient algebra of the Hermitian form. -/
abbrev M := C.unitary.Coefficients

/-- The ambient matrix unit group in the same coordinates as the unitary model. -/
abbrev H := C.unitary.H

/-- Scalar matrices in the adjoint algebra. -/
def scalarMatrix : S →+* C.unitary.R :=
  C.unitary.matrixCoordinates.toRingHom.comp ((Matrix.scalar (Fin n)).comp C.scalar)

@[simp] theorem scalarMatrix_apply (s : S) (w : C.unitary.W) (i j : Fin n) :
    C.scalarMatrix s w i j = if i = j then C.scalar s w else 0 := by
  change Matrix.diagonal (fun _ => C.scalar s) i j w = _
  by_cases h : i = j <;> simp [h]

private theorem scalarMatrix_component (s : S) (w : C.unitary.W) :
    C.scalarMatrix s w = Matrix.scalar (Fin n) (C.scalar s w) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

/-- The relative scalar algebra structure on the matrix product. -/
instance matrixAlgebra : Algebra S C.unitary.R := C.scalarMatrix.toAlgebra' (by
  intro s A
  funext w
  change C.scalarMatrix s w * A w = A w * C.scalarMatrix s w
  rw [C.scalarMatrix_component]
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _)

private theorem scalar_fixed (s : S) :
    C.unitary.involution (C.scalarMatrix s) = C.scalarMatrix s := by
  have hs := (C.fixedCoefficients (C.scalar s)).2 ⟨s, rfl⟩
  have he (w : C.unitary.W) :
      C.unitary.c w (C.scalar s (C.unitary.bar w)) = C.scalar s w := congrFun hs w
  funext w
  rw [C.unitary.involution_apply]
  have hdiag : C.unitary.conjugateTranspose (C.scalarMatrix s) w = C.scalarMatrix s w := by
    ext i j
    change C.unitary.c w (C.scalarMatrix s (C.unitary.bar w) j i) = _
    by_cases hij : i = j
    · subst j
      simpa [C.scalarMatrix_apply] using he w
    · simp [C.scalarMatrix_apply, hij, Ne.symm hij]
  rw [hdiag]
  have hcomm : C.scalarMatrix s w * (C.unitary.form w).val =
      (C.unitary.form w).val * C.scalarMatrix s w := by
    rw [C.scalarMatrix_component]
    exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _
  rw [← hcomm, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- The existing adjoint involution, linear over the multipliers. -/
def adjoint : AlgebraInvolution S C.unitary.R where
  linear :=
    { toFun := C.unitary.involution
      map_add' := C.unitary.involution.apply_add
      map_smul' := fun s X => by
        change C.unitary.involution (C.scalarMatrix s * X) = C.scalarMatrix s * C.unitary.involution X
        rw [C.unitary.involution.apply_mul, C.scalar_fixed]
        exact (Algebra.commutes s (C.unitary.involution X)).symm }
  map_one := C.unitary.involution.apply_one
  map_mul := C.unitary.involution.apply_mul
  involutive := C.unitary.involution.involutive

/-- The similitude group with its scalar multiplier recorded. -/
abbrev G := C.adjoint.similitudes

/-- The homomorphism forgetting the recorded multiplier. -/
abbrev matrixUnit : C.G →* C.H := C.adjoint.underlyingUnit

/-- The multiplier to `Sˣ`. -/
abbrev multiplier : C.G →* Sˣ := C.adjoint.multiplier

/-- The existing unitary group sits in the similitude group at multiplier one. -/
def unitaryInclusion : C.unitary.G →* C.G := C.adjoint.unitaryInclusion

/-- The existing unitary group identifies with the kernel of the multiplier. -/
def unitaryEquivKernel : C.unitary.G ≃* C.multiplier.ker := C.adjoint.unitaryEquivKernel

private theorem isClosedEmbedding_scalarMatrix [NeZero n] : IsClosedEmbedding C.scalarMatrix := by
  let e (x : C.M) : C.unitary.R := C.unitary.matrixCoordinates (Matrix.scalar (Fin n) x)
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let p (A : C.unitary.R) : C.M := fun w => A w i i
  have hp : Continuous p := continuous_pi fun w =>
    (continuous_apply i).comp ((continuous_apply i).comp (continuous_apply w))
  have he : Continuous e := by
    refine continuous_pi fun w => continuous_pi fun j => continuous_pi fun k => ?_
    change Continuous (fun x : C.M => Matrix.diagonal (fun _ => x) j k w)
    by_cases h : j = k <;> simp only [Matrix.diagonal_apply, h, ite_true, ite_false, Pi.zero_apply]
    · exact continuous_apply w
    · exact continuous_const
  have hpe : Function.LeftInverse p e := fun x => by
    funext w
    change Matrix.diagonal (fun _ => x) i i w = _
    simp
  have hclosed : IsClosed (Set.range e) := by
    have h : Set.range e = {A | e (p A) = A} := by
      ext A
      exact ⟨fun ⟨x, hx⟩ => hx ▸ congrArg e (hpe x), fun h => ⟨p A, h⟩⟩
    rw [h]
    exact isClosed_eq (he.comp hp) continuous_id
  exact (IsClosedEmbedding.mk (hpe.isEmbedding hp he) hclosed).comp C.scalar_closedEmbedding

section TopologicalGroup

@[fun_prop] theorem continuous_matrixUnit : Continuous C.matrixUnit :=
  continuous_fst.comp continuous_subtype_val

private theorem continuous_unitAdjoint : Continuous C.unitary.involution.units :=
  C.unitary.continuous_twist.inv

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Forgetting the multiplier is a closed embedding for the matrix topology. -/
theorem isClosedEmbedding_matrixUnit : IsClosedEmbedding C.matrixUnit := by
  let c : Sˣ →* C.H := AlgebraInvolution.scalarUnits
  have hc : IsClosedEmbedding c := C.isClosedEmbedding_scalarMatrix.units_map
  let q (x : C.H) : C.H := x * C.unitary.involution.units x
  have hq : Continuous q := continuous_id.mul C.continuous_unitAdjoint
  have he (g : C.G) : c (C.multiplier g) = q (C.matrixUnit g) :=
    ((C.adjoint.mem_similitudes_iff_units g.val).mp g.property).symm
  have hclosed : IsClosed (C.adjoint.similitudes : Set (C.H × Sˣ)) := by
    have h : (C.adjoint.similitudes : Set (C.H × Sˣ)) = {g | q g.1 = c g.2} := by
      ext g
      exact C.adjoint.mem_similitudes_iff_units g
    rw [h]
    exact isClosed_eq (hq.comp continuous_fst) (hc.continuous.comp continuous_snd)
  have hem : IsEmbedding (fun g : C.G => (C.matrixUnit g, q (C.matrixUnit g))) :=
    have hsub : IsClosedEmbedding (Subtype.val : C.G → C.H × Sˣ) :=
      ⟨IsEmbedding.subtypeVal, by simpa using hclosed⟩
    have hpair : (fun g : C.G => (C.matrixUnit g, q (C.matrixUnit g))) =
        (Prod.map id c ∘ Subtype.val) := funext fun g => Prod.ext rfl (he g).symm
    hpair ▸ ((IsClosedEmbedding.id.prodMap hc).comp hsub).isEmbedding
  refine ⟨IsEmbedding.of_comp C.continuous_matrixUnit (continuous_id.prodMk hq) hem, ?_⟩
  have hr : Set.range C.matrixUnit = q ⁻¹' Set.range c := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C.multiplier x, he x⟩
    · rintro ⟨s, hs⟩
      exact ⟨⟨(g, s), (C.adjoint.mem_similitudes_iff_units _).mpr hs.symm⟩, rfl⟩
  rw [hr]
  exact hc.isClosed_range.preimage hq

theorem matrixUnit_injective : Function.Injective C.matrixUnit :=
  C.isClosedEmbedding_matrixUnit.injective

/-- The hyperspecial level is the intersection with the units of the matrix order. -/
def K : CompactOpenLevel C.G where
  openSubgroup := C.unitary.KH.openSubgroup.comap C.matrixUnit C.continuous_matrixUnit
  isCompact := C.isClosedEmbedding_matrixUnit.isCompact_preimage C.unitary.KH.isCompact

instance : LocallyCompactSpace C.G := by
  let : LocallyCompactSpace C.unitary.R :=
    inferInstanceAs (LocallyCompactSpace (∀ w : C.unitary.W, Fin n → Fin n → C.unitary.B w))
  exact C.isClosedEmbedding_matrixUnit.locallyCompactSpace

end TopologicalGroup

section CoefficientMaps

variable {T : Type b} [CommRing T] [TopologicalSpace T] (E : SimilitudeModel.{z, w} T n)

private def formUnit : C.H := MulEquiv.piUnits.symm C.unitary.form

private theorem map_formUnit (f : C.M →+* E.M) :
    Units.map (C.unitary.mapCoefficients E.unitary f).toMonoidHom C.formUnit = E.formUnit := by
  apply Units.ext
  funext k i j
  change f (fun w => ((C.unitary.J w).val i j : C.unitary.B w)) k =
    ((E.unitary.J k).val i j : E.unitary.B k)
  simp only [C.standardForm, E.standardForm]
  by_cases h : i.rev = j
  · simp only [h, ite_true]
    exact congrFun (map_one f) k
  · simp only [h, ite_false]
    exact congrFun (map_zero f) k

/-- A coefficient map compatible with conjugation preserves the adjoint of the standard form. -/
theorem map_adjoint (f : C.M →+* E.M)
    (hf : ∀ a, f (C.unitary.coefficientConjugation a) =
      E.unitary.coefficientConjugation (f a)) (A : C.unitary.R) :
    C.unitary.mapCoefficients E.unitary f (C.adjoint A) =
      E.adjoint (C.unitary.mapCoefficients E.unitary f A) := by
  let m := C.unitary.mapCoefficients E.unitary f
  have ht : m (C.unitary.conjugateTranspose A) = E.unitary.conjugateTranspose (m A) := by
    funext k i j
    exact congrFun (hf (fun w => A w j i)) k
  have hJ : m (C.formUnit : C.unitary.R) = (E.formUnit : E.unitary.R) :=
    congrArg Units.val (C.map_formUnit E f)
  have hJi : m (C.formUnit⁻¹ : C.H).val = (E.formUnit⁻¹ : E.H).val :=
    congrArg (fun x : E.H => x⁻¹.val) (C.map_formUnit E f)
  change m (C.formUnit.val * C.unitary.conjugateTranspose A * (C.formUnit⁻¹ : C.H).val) =
    E.formUnit.val * E.unitary.conjugateTranspose (m A) * (E.formUnit⁻¹ : E.H).val
  rw [map_mul, map_mul, hJ, ht, hJi]

/-- Coefficient and multiplier maps induce a homomorphism of similitude groups. -/
def map (f : C.M →+* E.M) (g : S →+* T)
    (hf : ∀ a, f (C.unitary.coefficientConjugation a) =
      E.unitary.coefficientConjugation (f a))
    (hg : ∀ s, f (C.scalar s) = E.scalar (g s)) : C.G →* E.G :=
  C.adjoint.map E.adjoint (C.unitary.mapCoefficients E.unitary f) g
    (C.map_adjoint E f hf) (fun s => by
      funext k i j
      change f (fun w => C.scalarMatrix s w i j) k = E.scalarMatrix (g s) k i j
      simp only [C.scalarMatrix_apply, E.scalarMatrix_apply]
      by_cases h : i = j
      · simp [h, hg]
      · simp only [h, ite_false]
        exact congrFun (map_zero f) k)

end CoefficientMaps

end SimilitudeModel

/-- A finite product of unramified extensions of a characteristic-zero local field. -/
structure UnramifiedEtaleCoordinates (F : Type r) [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] where
  I : Type a
  [finite : Finite I]
  [nonempty : Nonempty I]
  B : I → Type b
  [field : ∀ i, Field (B i)]
  [algebra : ∀ i, Algebra F (B i)]
  [finiteOver : ∀ i, Module.Finite F (B i)]
  localData : ∀ i, LocalFieldData (B i)
  unramified (i : I) (x : F) :
    (localData i).discreteValuation (algebraMap F (B i) x) =
      (LocalFieldData.ofInstances F).discreteValuation x

namespace UnramifiedEtaleCoordinates

attribute [instance] finite nonempty field algebra finiteOver

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (P : UnramifiedEtaleCoordinates.{a, b} F)

instance (i : P.I) : TopologicalSpace (P.B i) := (P.localData i).topology
instance (i : P.I) : ValuativeRel (P.B i) := (P.localData i).valuativeRel
instance (i : P.I) : IsNonarchimedeanLocalField (P.B i) := (P.localData i).localField

/-- The multiplier algebra with its product ring structure and product topology. -/
abbrev L := ∀ i, P.B i

end UnramifiedEtaleCoordinates

/-- Antidiagonal unitary similitude coordinates over `F` and its cyclic unramified algebra.
The tensor coordinate law identifies the scalar-extended coefficient algebra. -/
structure UnramifiedSimilitudeDatum (F : Type r) [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F] (n : ℕ) where
  base : SimilitudeModel.{u, v} F n
  quadratic : letI := base.scalar.toAlgebra; Module.finrank F base.M = 2
  extension : UnramifiedEtaleCoordinates.{a, b} F
  degree : ℕ
  generator : extension.L ≃ₐ[F] extension.L
  cyclic : IsCyclicAlgebra generator degree
  upper : SimilitudeModel.{z, w} extension.L n
  coefficientExtend : base.M →+* upper.M
  componentSource : upper.unitary.W → base.unitary.W
  componentExtend (w : upper.unitary.W) :
    base.unitary.B (componentSource w) →+* upper.unitary.B w
  coefficientExtend_apply (x : base.M) (w : upper.unitary.W) :
    coefficientExtend x w = componentExtend w (x (componentSource w))
  coefficientExtend_closed : IsClosedEmbedding coefficientExtend
  coefficientExtend_conj (x : base.M) :
    coefficientExtend (base.unitary.coefficientConjugation x) =
      upper.unitary.coefficientConjugation (coefficientExtend x)
  coefficientExtend_scalar (x : F) :
    coefficientExtend (base.scalar x) = upper.scalar (algebraMap F extension.L x)
  tensorCoordinates : letI := base.scalar.toAlgebra; (extension.L ⊗[F] base.M) ≃+* upper.M
  tensorCoordinates_tmul (s : extension.L) (m : base.M) :
    letI := base.scalar.toAlgebra
    tensorCoordinates (s ⊗ₜ[F] m) = upper.scalar s * coefficientExtend m

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The scalar base change on matrices in the unitary coordinates. -/
abbrev matrixExtend :=
  D.base.unitary.mapCoefficients D.upper.unitary D.coefficientExtend

/-- Base change on ambient matrix units. -/
def ambientExtend : D.base.H →* D.upper.H := Units.map D.matrixExtend.toMonoidHom

/-- Base change on the similitude groups. -/
def baseChange : D.base.G →* D.upper.G :=
  D.base.map D.upper D.coefficientExtend (algebraMap F D.extension.L)
    D.coefficientExtend_conj D.coefficientExtend_scalar

@[simp] theorem baseChange_matrixUnit (g : D.base.G) :
    D.upper.matrixUnit (D.baseChange g) = D.ambientExtend (D.base.matrixUnit g) := rfl

theorem isClosedEmbedding_ambientExtend : IsClosedEmbedding D.ambientExtend :=
  (D.base.unitary.isClosedEmbedding_mapCoefficients D.upper.unitary
    D.coefficientExtend D.coefficientExtend_closed).units_map

theorem isClosedEmbedding_baseChange [NeZero n] : IsClosedEmbedding D.baseChange :=
  IsClosedEmbedding.of_comp D.upper.isClosedEmbedding_matrixUnit.isEmbedding
    (D.isClosedEmbedding_ambientExtend.comp D.base.isClosedEmbedding_matrixUnit)

local instance : Algebra F D.base.M := D.base.scalar.toAlgebra

private def tensorAction : (D.extension.L ⊗[F] D.base.M) ≃ₐ[F]
    (D.extension.L ⊗[F] D.base.M) :=
  Algebra.TensorProduct.congr D.generator (AlgEquiv.refl : D.base.M ≃ₐ[F] D.base.M)

/-- The generator acts on the extended coefficients through the first tensor factor. -/
def coefficientAction : D.upper.M ≃+* D.upper.M :=
  (D.tensorCoordinates.symm.trans D.tensorAction.toRingEquiv).trans D.tensorCoordinates

private theorem coefficientAction_tmul (s : D.extension.L) (m : D.base.M) :
    D.coefficientAction (D.upper.scalar s * D.coefficientExtend m) =
      D.upper.scalar (D.generator s) * D.coefficientExtend m := by
  rw [← D.tensorCoordinates_tmul, ← D.tensorCoordinates_tmul]
  simp [coefficientAction, tensorAction]

@[simp] theorem coefficientAction_extend (m : D.base.M) :
    D.coefficientAction (D.coefficientExtend m) = D.coefficientExtend m := by
  simpa using D.coefficientAction_tmul 1 m

@[simp] theorem coefficientAction_scalar (s : D.extension.L) :
    D.coefficientAction (D.upper.scalar s) = D.upper.scalar (D.generator s) := by
  simpa using D.coefficientAction_tmul s 1

theorem coefficientAction_conj (x : D.upper.M) :
    D.coefficientAction (D.upper.unitary.coefficientConjugation x) =
      D.upper.unitary.coefficientConjugation (D.coefficientAction x) := by
  obtain ⟨x, rfl⟩ := D.tensorCoordinates.surjective x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    have hfix (s : D.extension.L) :
        D.upper.unitary.coefficientConjugation (D.upper.scalar s) = D.upper.scalar s :=
      (D.upper.fixedCoefficients _).mpr ⟨s, rfl⟩
    simp only [D.tensorCoordinates_tmul, map_mul, D.coefficientAction_scalar,
      D.coefficientAction_extend, hfix, ← D.coefficientExtend_conj]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tensorAction_pow_tmul (j : ℕ) (s : D.extension.L) (m : D.base.M) :
    (D.tensorAction ^ j) (s ⊗ₜ[F] m) = (D.generator ^ j) s ⊗ₜ[F] m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    simp [tensorAction]

private theorem coefficientAction_pow (j : ℕ) (x : D.extension.L ⊗[F] D.base.M) :
    (D.coefficientAction ^ j) (D.tensorCoordinates x) =
      D.tensorCoordinates ((D.tensorAction ^ j) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, AlgEquiv.mul_apply, ih]
    simp [coefficientAction]

theorem coefficientAction_period : D.coefficientAction ^ D.degree = 1 := by
  apply RingEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := D.tensorCoordinates.surjective y
  rw [D.coefficientAction_pow]
  apply congrArg D.tensorCoordinates
  induction x using TensorProduct.inductionOn with
  | tmul s m => rw [D.tensorAction_pow_tmul, D.cyclic.pow_eq_one]; rfl
  | add x y hx hy => rw [map_add, hx, hy]

/-- Fixed coefficient elements are exactly the base coefficients.
In a tensor basis, the generator must fix each coefficient in the multiplier algebra. -/
theorem coefficientAction_fixed (m : D.upper.M) :
    D.coefficientAction m = m ↔ m ∈ Set.range D.coefficientExtend := by
  classical
  constructor
  · intro hm
    let b := Module.Free.chooseBasis F D.base.M
    let e := TensorProduct.equivFinsuppOfBasisRight (M := D.extension.L) b
    obtain ⟨c, hc⟩ := (e.symm.toEquiv.trans D.tensorCoordinates.toEquiv).surjective m
    change D.tensorCoordinates (e.symm c) = m at hc
    have hsum (d : _ →₀ D.extension.L) : e.symm d = d.sum (fun i s => s ⊗ₜ[F] b i) :=
      TensorProduct.equivFinsuppOfBasisRight_symm_apply b d
    let g : D.extension.L →ₗ[F] D.extension.L := D.generator.toLinearEquiv.toLinearMap
    have hact : D.tensorAction (e.symm c) = e.symm (c.mapRange g (map_zero g)) := by
      rw [hsum, hsum]
      simp only [Finsupp.sum, map_sum, tensorAction, Algebra.TensorProduct.congr_apply,
        Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq]
      rw [Finsupp.support_mapRange_of_injective (map_zero g) c D.generator.injective]
      simp [g]
    have hfix : c.mapRange g (map_zero g) = c := by
      apply e.symm.injective
      rw [← hact]
      apply D.tensorCoordinates.injective
      rw [← (by simpa only [pow_one] using D.coefficientAction_pow 1 (e.symm c) :
        D.coefficientAction (D.tensorCoordinates (e.symm c)) =
          D.tensorCoordinates (D.tensorAction (e.symm c))), hc, hm]
    have hdesc (i) : ∃ t : F, algebraMap F D.extension.L t = c i :=
      D.cyclic.2.2.2.2 _ (congrArg (fun d => d i) hfix)
    choose t ht using hdesc
    refine ⟨∑ i ∈ c.support, t i • b i, ?_⟩
    rw [← hc, hsum]
    simp only [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ht, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      D.tensorCoordinates_tmul, map_one, one_mul]
  · rintro ⟨x, rfl⟩
    exact D.coefficientAction_extend x

/-- The generator on matrices over the extended coefficient algebra. -/
def matrixAction : D.upper.unitary.R ≃+* D.upper.unitary.R :=
  (D.upper.unitary.matrixCoordinates.symm.trans D.coefficientAction.mapMatrix).trans
    D.upper.unitary.matrixCoordinates

/-- The generator on ambient matrix units. -/
def ambientAction : MulAut D.upper.H := Units.mapEquiv D.matrixAction.toMulEquiv

@[simp] theorem ambientAction_pow_apply (j : ℕ) (x : D.upper.H) (k : D.upper.unitary.W)
    (i h : Fin n) :
    ((D.ambientAction ^ j) x).val k i h =
      (D.coefficientAction ^ j) (fun w => x.val w i h) k := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, RingAut.mul_apply]
    change D.coefficientAction (fun w => ((D.ambientAction ^ j) x).val w i h) k = _
    rw [show (fun w => ((D.ambientAction ^ j) x).val w i h) =
        (D.coefficientAction ^ j) (fun w => x.val w i h) from funext ih]

theorem ambientAction_period : D.ambientAction ^ D.degree = 1 := by
  apply MulEquiv.ext
  intro x
  apply Units.ext
  funext k i j
  rw [D.ambientAction_pow_apply, D.coefficientAction_period]
  rfl

private theorem unitsMap_mem_range {R S : Type*} [Monoid R] [Monoid S] (f : R →* S)
    (hf : Function.Injective f) {x : Sˣ} (hv : (x : S) ∈ Set.range f)
    (hi : (x⁻¹ : Sˣ).val ∈ Set.range f) : x ∈ Set.range (Units.map f) := by
  obtain ⟨v, hv⟩ := hv
  obtain ⟨i, hi⟩ := hi
  have hvi : v * i = 1 := hf (by rw [map_mul, hv, hi, map_one]; exact x.val_inv)
  have hiv : i * v = 1 := hf (by rw [map_mul, hv, hi, map_one]; exact x.inv_val)
  exact ⟨⟨v, i, hvi, hiv⟩, Units.ext hv⟩

/-- Fixed ambient units descend by descending the entries of the unit and its inverse. -/
theorem ambientAction_fixed (x : D.upper.H) :
    D.ambientAction x = x ↔ x ∈ Set.range D.ambientExtend := by
  have hentry (x : D.upper.H) (k : D.upper.unitary.W) (i j : Fin n) :
      (D.ambientAction x).val k i j =
        D.coefficientAction (fun w => x.val w i j) k := rfl
  constructor
  · intro hx
    have hdesc (y : D.upper.H) (hy : D.ambientAction y = y) :
        y.val ∈ Set.range D.matrixExtend := by
      have h (i j : Fin n) :
          D.coefficientAction (fun w => y.val w i j) = fun w => y.val w i j :=
        funext fun w => (hentry y w i j).symm.trans (congrArg (fun z : D.upper.H => z.val w i j) hy)
      choose m hm using fun i j => (D.coefficientAction_fixed _).mp (h i j)
      refine ⟨fun w => Matrix.of (fun i j => m i j w), ?_⟩
      funext w i j
      exact congrFun (hm i j) w
    exact unitsMap_mem_range D.matrixExtend.toMonoidHom
      (D.base.unitary.isClosedEmbedding_mapCoefficients D.upper.unitary _ D.coefficientExtend_closed).injective
      (hdesc x hx) (hdesc x⁻¹ (by rw [map_inv, hx]))
  · rintro ⟨y, rfl⟩
    apply Units.ext
    funext w i j
    exact congrFun (D.coefficientAction_extend (fun v => y.val v i j)) w

private def actionHom : D.upper.G →* D.upper.G :=
  D.upper.map D.upper D.coefficientAction.toRingHom D.generator.toRingHom
    D.coefficientAction_conj D.coefficientAction_scalar

section PositiveRank

variable [NeZero n]

/-- The action of the cyclic generator on the similitude group. -/
def action : MulAut D.upper.G :=
  MulEquiv.ofBijective D.actionHom (by
    have h (j : ℕ) (g : D.upper.G) :
        D.upper.matrixUnit ((D.actionHom^[j]) g) =
          (D.ambientAction ^ j) (D.upper.matrixUnit g) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply, ← ih]
        rfl
    have hp : D.actionHom^[D.degree] = id := by
      funext g
      apply D.upper.matrixUnit_injective
      rw [h, D.ambientAction_period]
      rfl
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero D.cyclic.pos.ne'
    have hl : Function.LeftInverse (D.actionHom^[j]) D.actionHom := fun g => by
      have he := congrFun hp g
      rw [hj, Function.iterate_succ_apply] at he
      exact he
    have hr : Function.RightInverse (D.actionHom^[j]) D.actionHom := fun g => by
      have he := congrFun hp g
      rw [hj, Function.iterate_succ_apply'] at he
      exact he
    exact ⟨hl.injective, hr.surjective⟩)

@[simp] theorem action_matrixUnit (g : D.upper.G) :
    D.upper.matrixUnit (D.action g) = D.ambientAction (D.upper.matrixUnit g) := rfl

@[simp] theorem action_multiplier (g : D.upper.G) :
    D.upper.multiplier (D.action g) =
      Units.map D.generator.toRingHom.toMonoidHom (D.upper.multiplier g) := rfl

@[simp] theorem action_pow_matrixUnit (j : ℕ) (g : D.upper.G) :
    D.upper.matrixUnit ((D.action ^ j) g) = (D.ambientAction ^ j) (D.upper.matrixUnit g) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply,
      D.action_matrixUnit, ih]

theorem action_period : D.action ^ D.degree = 1 := by
  apply MulEquiv.ext
  intro g
  apply D.upper.matrixUnit_injective
  rw [D.action_pow_matrixUnit, D.ambientAction_period]
  rfl

@[simp] theorem action_baseChange (g : D.base.G) : D.action (D.baseChange g) = D.baseChange g := by
  apply D.upper.matrixUnit_injective
  rw [D.action_matrixUnit, D.baseChange_matrixUnit]
  exact (D.ambientAction_fixed _).mpr ⟨D.base.matrixUnit g, rfl⟩

/-- The fixed similitudes are the base similitudes.
The multiplier and its inverse descend in the scalar algebra. -/
theorem action_fixed (g : D.upper.G) :
    D.action g = g ↔ g ∈ Set.range D.baseChange := by
  constructor
  · intro hg
    have hA := congrArg D.upper.matrixUnit hg
    rw [D.action_matrixUnit] at hA
    obtain ⟨x, hx⟩ := (D.ambientAction_fixed _).mp hA
    let f := algebraMap F D.extension.L
    let a := D.upper.multiplier g
    have ha : Units.map D.generator.toRingHom.toMonoidHom a = a :=
      (D.action_multiplier g).symm.trans (congrArg D.upper.multiplier hg)
    have hfix (s : D.extension.Lˣ)
        (hs : Units.map D.generator.toRingHom.toMonoidHom s = s) :
        s.val ∈ Set.range f := D.cyclic.2.2.2.2 _ (congrArg Units.val hs)
    let : Nontrivial D.extension.L := Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
    obtain ⟨s, hs⟩ := unitsMap_mem_range f.toMonoidHom f.injective
      (hfix a ha) (hfix a⁻¹ (by rw [map_inv, ha]))
    have hmem : (x, s) ∈ D.base.adjoint.similitudes := by
      apply (D.base.adjoint.mem_similitudes_iff _).mpr
      apply (D.base.unitary.isClosedEmbedding_mapCoefficients D.upper.unitary _
        D.coefficientExtend_closed).injective
      have hscalar : D.matrixExtend (D.base.scalarMatrix s.val) =
          D.upper.scalarMatrix a.val := by
        have hscalar' := D.coefficientExtend_scalar s.val
        have hsa : f s.val = a.val := congrArg Units.val hs
        rw [hsa] at hscalar'
        funext k i j
        simp only [UnramifiedUnitaryDatum.mapCoefficients_apply, SimilitudeModel.scalarMatrix_apply]
        by_cases hij : i = j
        · simpa only [hij, ite_true] using congrFun hscalar' k
        · simp only [hij, ite_false]
          exact congrFun (map_zero D.coefficientExtend) k
      simp only [map_mul, D.base.map_adjoint D.upper D.coefficientExtend D.coefficientExtend_conj]
      change (D.ambientExtend x).val * D.upper.adjoint (D.ambientExtend x).val =
        D.matrixExtend (D.base.scalarMatrix s.val)
      rw [hx, hscalar]
      exact (D.upper.adjoint.mem_similitudes_iff _).mp g.property
    refine ⟨⟨(x, s), hmem⟩, ?_⟩
    apply D.upper.matrixUnit_injective
    exact hx
  · rintro ⟨x, rfl⟩
    exact D.action_baseChange x

end PositiveRank

end UnramifiedSimilitudeDatum

section OrderedNorm

variable {A : Type*} [Group A]

/-- Multiply the translates under a group automorphism in increasing exponent order. -/
def orderedNorm (σ : MulAut A) (d : ℕ) (x : A) : A :=
  ((List.range d).map fun i => (σ ^ i) x).prod

@[simp] theorem orderedNorm_zero (σ : MulAut A) (x : A) : orderedNorm σ 0 x = 1 := rfl

theorem orderedNorm_succ (σ : MulAut A) (d : ℕ) (x : A) :
    orderedNorm σ (d + 1) x = orderedNorm σ d x * (σ ^ d) x := by
  simp [orderedNorm, List.range_succ]

theorem orderedNorm_hom {B : Type*} [Group B] (f : A →* B) (σ : MulAut A) (τ : MulAut B)
    (h : ∀ x, f (σ x) = τ (f x)) (d : ℕ) (x : A) :
    f (orderedNorm σ d x) = orderedNorm τ d (f x) := by
  have hp (i : ℕ) : f ((σ ^ i) x) = (τ ^ i) (f x) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h, ih]
  induction d with
  | zero => simp
  | succ d ih => rw [orderedNorm_succ, orderedNorm_succ, map_mul, ih, hp]

theorem orderedNorm_twistedConj (σ : MulAut A) (d : ℕ) (x δ : A) :
    orderedNorm σ d (x⁻¹ * δ * σ x) =
      x⁻¹ * orderedNorm σ d δ * (σ ^ d) x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [orderedNorm_succ, orderedNorm_succ, ih, map_mul, map_mul, map_inv, pow_succ, MulAut.mul_apply]
    group

theorem apply_orderedNorm (σ : MulAut A) (d : ℕ) (x : A) :
    σ (orderedNorm σ d x) = x⁻¹ * orderedNorm σ d x * (σ ^ d) x := by
  change σ.toMonoidHom (orderedNorm σ d x) = _
  rw [orderedNorm_hom σ.toMonoidHom σ σ (fun _ => rfl)]
  simpa using orderedNorm_twistedConj σ d x x

end OrderedNorm

namespace UnramifiedSimilitudeDatum

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

/-- The determinant norm on the units of the cyclic multiplier algebra. -/
def scalarNorm : D.extension.Lˣ →* Fˣ := Units.map (Algebra.norm F)

variable [NeZero n]

/-- The ordered cyclic norm in the upper similitude group. -/
def norm (δ : D.upper.G) : D.upper.G := orderedNorm D.action D.degree δ

theorem norm_matrixUnit (δ : D.upper.G) :
    D.upper.matrixUnit (D.norm δ) =
      orderedNorm D.ambientAction D.degree (D.upper.matrixUnit δ) :=
  orderedNorm_hom D.upper.matrixUnit D.action D.ambientAction D.action_matrixUnit D.degree δ

/-- The multiplier of the ordered norm is the embedded determinant norm of the multiplier. -/
theorem norm_multiplier (δ : D.upper.G) :
    D.upper.multiplier (D.norm δ) =
      Units.map (algebraMap F D.extension.L).toMonoidHom (D.scalarNorm (D.upper.multiplier δ)) := by
  let σ : MulAut D.extension.Lˣ := Units.mapEquiv D.generator.toRingEquiv.toMulEquiv
  rw [norm, orderedNorm_hom D.upper.multiplier D.action σ D.action_multiplier]
  apply Units.ext
  have hp (i : ℕ) (a : D.extension.Lˣ) : ((σ ^ i) a).val = (D.generator ^ i) a.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, AlgEquiv.mul_apply]
      change D.generator (((σ ^ i) a).val) = _
      rw [ih]
  have hn (i : ℕ) (a : D.extension.Lˣ) :
      (orderedNorm σ i a).val = ∏ j ∈ Finset.range i, (D.generator ^ j) a.val := by
    induction i with
    | zero => simp
    | succ i ih => rw [orderedNorm_succ, Finset.prod_range_succ, Units.val_mul, ih, hp]
  rw [hn]
  exact D.cyclic.prod_powers_eq_algebraMap_norm _

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary

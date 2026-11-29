import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.FiniteAlgebraUnits
import Langlands.Algebra.ReducedNormEvaluation

/-! # Finite adelic units in scalar-extension coordinates -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Global.FiniteAlgebraAdelicCoordinates

open Langlands.GroupScheme AdelicGroupPoints Module

universe u

variable {F A : Type u} [Field F] [NumberField F] [Ring A] [Algebra F A]
  {d : ℕ} (b : Basis (Fin d) F A)

/-- Evaluation of a finite adele in the completion. -/
def eval (p : FinitePlace F) : FiniteAdeles F →ₐ[F] FiniteCompletion F p where
  toRingHom := RestrictedProduct.evalRingHom (FiniteCompletion F) p
  commutes' _ := rfl

/-- Evaluation in the scalar factor of a finite-adelic tensor. -/
def evalTensor (p : FinitePlace F) : FiniteAdeles F ⊗[F] A →ₐ[F] FiniteCompletion F p ⊗[F] A :=
  Algebra.TensorProduct.map (eval p) (AlgHom.id F A)

/-- A finite family of scalar-extended coordinates is integral at almost every finite place. -/
def EventuallyIntegral (z : ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A) : Prop :=
  ∀ᶠ p : FinitePlace F in cofinite, ∀ i, (b.baseChange (FiniteCompletion F p)).repr (z p) i ∈
    p.adicCompletionIntegers F

include b in
/-- The pointwise evaluation maps jointly distinguish the finite-adelic tensors. -/
theorem ext_evalTensor {x y : FiniteAdeles F ⊗[F] A}
    (h : ∀ p, evalTensor p x = evalTensor p y) : x = y := by
  apply (b.baseChange (FiniteAdeles F)).repr.injective
  apply Finsupp.ext
  intro i
  apply RestrictedProduct.ext
  intro p
  change eval p ((b.baseChange (FiniteAdeles F)).repr x i) =
    eval p ((b.baseChange (FiniteAdeles F)).repr y i)
  simpa only [evalTensor, ReducedNorm.coordinates_naturality] using
    congrArg (fun z => (b.baseChange (FiniteCompletion F p)).repr z i) (h p)

/-- Assemble the base-changed basis coordinates into finite adeles. -/
def ofCoordinates (z : ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A)
    (h : EventuallyIntegral b z) : FiniteAdeles F ⊗[F] A :=
  (b.baseChange (FiniteAdeles F)).equivFun.symm
    (fun i => ⟨fun p => (b.baseChange (FiniteCompletion F p)).repr (z p) i,
      h.mono fun _ hp => hp i⟩)

@[simp]
theorem evalTensor_ofCoordinates (z : ∀ p : FinitePlace F, FiniteCompletion F p ⊗[F] A)
    (h : EventuallyIntegral b z) (p : FinitePlace F) : evalTensor p (ofCoordinates b z h) = z p := by
  apply (b.baseChange (FiniteCompletion F p)).repr.injective
  apply Finsupp.ext
  intro i
  rw [evalTensor, ReducedNorm.coordinates_naturality]
  let a : Fin d → FiniteAdeles F := fun j =>
    ⟨fun v => (b.baseChange (FiniteCompletion F v)).repr (z v) j, h.mono fun _ hv => hv j⟩
  change eval p ((b.baseChange (FiniteAdeles F)).repr
    ((b.baseChange (FiniteAdeles F)).equivFun.symm a) i) = _
  simp only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- Glue a local family of units by assembling both the values and the inverses. -/
def unitsOfCoordinates (z : ∀ p : FinitePlace F, (FiniteCompletion F p ⊗[F] A)ˣ)
    (h : EventuallyIntegral b (fun p => (z p).val))
    (hInv : EventuallyIntegral b (fun p => ((z p)⁻¹).val)) : (FiniteAdeles F ⊗[F] A)ˣ where
  val := ofCoordinates b (fun p => (z p).val) h
  inv := ofCoordinates b (fun p => ((z p)⁻¹).val) hInv
  val_inv := by
    apply ext_evalTensor b
    intro p
    rw [map_mul, map_one, evalTensor_ofCoordinates, evalTensor_ofCoordinates]
    exact (z p).val_inv
  inv_val := by
    apply ext_evalTensor b
    intro p
    rw [map_mul, map_one, evalTensor_ofCoordinates, evalTensor_ofCoordinates]
    exact (z p).inv_val

@[simp]
theorem unitsOfCoordinates_eval (z : ∀ p : FinitePlace F, (FiniteCompletion F p ⊗[F] A)ˣ)
    (h : EventuallyIntegral b (fun p => (z p).val))
    (hInv : EventuallyIntegral b (fun p => ((z p)⁻¹).val)) (p : FinitePlace F) :
    Units.map (evalTensor p).toMonoidHom (unitsOfCoordinates b z h hInv) = z p :=
  Units.ext (evalTensor_ofCoordinates b (fun q => (z q).val) h p)

/-- The local tensors of every finite-adelic tensor have integral coordinates almost everywhere. -/
theorem eventuallyIntegral_evalTensor (x : FiniteAdeles F ⊗[F] A) :
    EventuallyIntegral b (fun p => evalTensor p x) := by
  apply eventually_all.mpr
  intro i
  simp only [evalTensor, ReducedNorm.coordinates_naturality]
  exact ((b.baseChange (FiniteAdeles F)).repr x i).2

local notation "G" => FiniteAlgebraUnits.groupScheme b

/-- Tensor-unit coordinates of the actual points at a finite place. -/
abbrev localUnits (p : FinitePlace F) : PlaceGroupPoints F G (.inr p) ≃*
    (FiniteCompletion F p ⊗[F] A)ˣ :=
  FiniteAlgebraUnits.affinePointsEquiv b (placeCompletion F (.inr p))

private theorem finiteProjection_units (x : FiniteAdelicGroupPoints F G) (p : FinitePlace F) :
    localUnits b p ((G).affinePointMap (CommAlgCat.ofHom (eval p)) x) =
      Units.map (evalTensor p).toMonoidHom
        (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F (FiniteAdeles F)) x) :=
  FiniteAlgebraUnits.affinePointsEquiv_naturality b (CommAlgCat.ofHom (eval p)) x

/-- The coordinates of any actual finite adelic point and its inverse are integral almost everywhere. -/
theorem eventuallyIntegral_finiteProjection (x : FiniteAdelicGroupPoints F G) :
    ∀ᶠ p : FinitePlace F in cofinite,
      let y := localUnits b p ((G).affinePointMap (CommAlgCat.ofHom (eval p)) x)
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr y.val i ∈ p.adicCompletionIntegers F) ∧
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr (y⁻¹).val i ∈ p.adicCompletionIntegers F) := by
  let z := FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F (FiniteAdeles F)) x
  filter_upwards [eventuallyIntegral_evalTensor b z.val,
    eventuallyIntegral_evalTensor b (z⁻¹).val] with p hp hpInv
  dsimp only
  rw [finiteProjection_units, ← map_inv]
  exact ⟨hp, hpInv⟩

/-- A family of local levels uniformly integral on tensor-unit coordinates is uniformly
integral on each regular function. -/
theorem isUniformlyIntegral_of_coordinates
    (U : ∀ p : Place F, Subgroup (PlaceGroupPoints F G p))
    (hU : ∀ᶠ p : FinitePlace F in cofinite, ∀ y ∈ U (.inr p),
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr (localUnits b p y).val i ∈
        p.adicCompletionIntegers F) ∧
      (∀ i, (b.baseChange (FiniteCompletion F p)).repr ((localUnits b p y)⁻¹).val i ∈
        p.adicCompletionIntegers F)) : IsUniformlyIntegral F G U := by
  classical
  intro a
  let q (p : FinitePlace F) : U (.inr p) :=
    if h : ∃ y : U (.inr p), (G).affinePointEvaluation (placeCompletion F (.inr p)) y.val a ∉
        p.adicCompletionIntegers F then Classical.choose h else 1
  let z (p : FinitePlace F) := localUnits b p (q p).val
  have h : EventuallyIntegral b (fun p => (z p).val) :=
    hU.mono fun p hp => (hp _ (q p).property).1
  have hInv : EventuallyIntegral b (fun p => ((z p)⁻¹).val) :=
    hU.mono fun p hp => (hp _ (q p).property).2
  let x := (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F (FiniteAdeles F))).symm
    (unitsOfCoordinates b z h hInv)
  have hx (p : FinitePlace F) : (G).affinePointMap (CommAlgCat.ofHom (eval p)) x = (q p).val := by
    apply (localUnits b p).injective
    rw [finiteProjection_units]
    change Units.map (evalTensor p).toMonoidHom
      (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of F (FiniteAdeles F)) x) = z p
    simp only [x, MulEquiv.apply_symm_apply, unitsOfCoordinates_eval]
  have he (p : FinitePlace F) :
      (G).affinePointEvaluation (placeCompletion F (.inr p)) (q p).val a =
        ((G).affinePointEvaluation (CommAlgCat.of F (FiniteAdeles F)) x a) p := by
    rw [← hx p]
    exact (G).affinePointEvaluation_map (CommAlgCat.ofHom (eval p)) x a
  filter_upwards [((G).affinePointEvaluation (CommAlgCat.of F (FiniteAdeles F)) x a).2]
    with p hp y hy
  by_contra hbad
  have hq : ∃ y : U (.inr p), (G).affinePointEvaluation (placeCompletion F (.inr p)) y.val a ∉
      p.adicCompletionIntegers F := ⟨⟨y, hy⟩, hbad⟩
  have hqbad : (G).affinePointEvaluation (placeCompletion F (.inr p)) (q p).val a ∉
      p.adicCompletionIntegers F := by
    simpa only [q, dite_eq_left hq] using Classical.choose_spec hq
  exact hqbad (he p ▸ hp)

end Langlands.Global.FiniteAlgebraAdelicCoordinates

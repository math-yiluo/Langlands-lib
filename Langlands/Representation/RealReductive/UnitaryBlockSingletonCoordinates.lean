import Langlands.Analysis.PiProductDerivatives
import Langlands.Representation.RealReductive.UnitaryCollisionRootCoordinates
import Langlands.Representation.RealReductive.UnitaryLieUniformDerivativeBounds

/-! # Singleton coordinates for unitary eigenvalue blocks -/

noncomputable section

open Function Set
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ)

local notation "B" => UnitaryDiagonalBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "One" => (PUnit : Type)
local notation "A" b:max => ProductMatrices One (k b)
local notation "X" b:max => TorusAngles One (k b)
local notation "R" b:max => {r : Fin (k b) × Fin (k b) // Prod.fst r < Prod.snd r}

/-- Read the angle vector of each eigenvalue block as a singleton product. -/
def unitaryBlockSingletonAngleEquiv : UnitaryBlockAngles a ≃L[ℝ] (∀ b : B, X b) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x b q ↦ x b.1 b.2 q.2
      invFun := fun x i c j ↦ x ⟨i, c⟩ (default, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ funext fun ⟨⟨⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Read the matrix of each eigenvalue block as a singleton product. -/
def unitaryBlockSingletonMatrixEquiv : UnitaryProductBlockMatrices a ≃L[ℝ] (∀ b : B, A b) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x b _ ↦ x b.1 b.2
      invFun := fun x i c ↦ x ⟨i, c⟩ default
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun _ ↦ funext fun ⟨⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem unitaryBlockSingletonAngleEquiv_apply (x : UnitaryBlockAngles a)
    (b : B) (q : PUnit.{1} × Fin (k b)) :
    unitaryBlockSingletonAngleEquiv a x b q = x b.1 b.2 q.2 :=
  rfl

@[simp] theorem unitaryBlockSingletonMatrixEquiv_apply (x : UnitaryProductBlockMatrices a)
    (b : B) (i : PUnit.{1}) :
    unitaryBlockSingletonMatrixEquiv a x b i = x b.1 b.2 :=
  rfl

/-- A positive root of one block is a collision root of the singleton factor
at the zero angle. -/
def unitaryBlockSingletonRootEquiv (b : B) :
    R b ≃ ↥(collisionRoots PUnit.{1} (k b) 0) where
  toFun r := ⟨(default, r.1), by simpa [collisionRoots] using r.2⟩
  invFun r := ⟨r.1.2, by simpa [collisionRoots] using r.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨⟨⟨⟩, j, l⟩, _⟩ ↦ Subtype.ext rfl

theorem unitaryBlockLinearVandermonde_eq_prod_singleton (x : UnitaryBlockAngles a) :
    unitaryBlockLinearVandermonde a x =
      ∏ b : B, unitaryLieVandermonde (unitaryBlockSingletonAngleEquiv a x b) := by
  rw [unitaryBlockLinearVandermonde, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  let f (z : Fin (k b) × Fin (k b)) := ((x b.1 b.2 z.1 - x b.1 b.2 z.2 : ℝ) : ℂ) * Complex.I
  rw [unitaryLieVandermonde, Fintype.prod_unique (ι := One)]
  change (∏ r : R b, f r.1) = ∏ j : Fin (k b), ∏ l : Fin (k b), if j < l then f (j, l) else 1
  calc
    (∏ r : R b, f r.1) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin (k b) × Fin (k b) ↦ r.1 < r.2), f r :=
      (Finset.prod_subtype _ (by simp) f).symm
    _ = _ := by rw [Finset.prod_filter, Fintype.prod_prod_type]

theorem unitaryBlockLinearVandermonde_ne_zero_iff (x : UnitaryBlockAngles a) :
    unitaryBlockLinearVandermonde a x ≠ 0 ↔
      ∀ b : B, unitaryBlockSingletonAngleEquiv a x b ∈ unitaryLieRegularAngles := by
  simp [unitaryBlockLinearVandermonde_eq_prod_singleton, Finset.prod_ne_zero_iff,
    mem_unitaryLieRegularAngles_iff_vandermonde_ne_zero]

variable [DecidableEq ι]

theorem unitaryBlockSingletonAngleEquiv_rootDirection (r : UnitaryBlockPositiveRoots a) :
    unitaryBlockSingletonAngleEquiv a (unitaryBlockRootDirection a r) =
      Pi.single r.1 (rootDirection PUnit.{1} (k r.1) (unitaryBlockSingletonRootEquiv a r.1 r.2)) := by
  obtain ⟨b, ⟨⟨j, l⟩, _⟩⟩ := r
  funext c q
  obtain ⟨⟨⟩, t⟩ := q
  by_cases h : c = b
  · subst c
    simp [unitaryBlockRootDirection, rootDirection, unitaryBlockSingletonRootEquiv, Pi.single_apply]
  · simp [unitaryBlockRootDirection, Pi.single_apply, h]

/-- On a product of functions of the individual blocks, the full collision
operator gives the product of the singleton collision operators. -/
theorem unitaryBlockCollisionDerivative_eq_prod_singleton
    {s : ∀ b : B, Set (X b)} (hs : ∀ b, IsOpen (s b))
    (f : ∀ b : B, X b → ℂ) (hf : ∀ b, ContDiffOn ℝ ∞ (f b) (s b))
    {x : UnitaryBlockAngles a} (hx : ∀ b, unitaryBlockSingletonAngleEquiv a x b ∈ s b) :
    unitaryBlockCollisionDerivative a (fun y ↦ ∏ b : B, f b (unitaryBlockSingletonAngleEquiv a y b)) x =
      ∏ b : B, collisionDerivative PUnit.{1} (k b) 0 (f b) (unitaryBlockSingletonAngleEquiv a x b) := by
  let e := unitaryBlockSingletonAngleEquiv a
  let g (y : ∀ b : B, X b) := ∏ b, f b (y b)
  let N := Fintype.card (UnitaryBlockPositiveRoots a)
  have hchain := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (x := x) (mem_univ _) N
  simp only [preimage_univ, iteratedFDerivWithin_univ] at hchain
  change iteratedFDeriv ℝ N (g ∘ e) x _ = _
  rw [hchain, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let r := (Fintype.equivFin (UnitaryBlockPositiveRoots a)).symm
  let v (b : B) (t : R b) :=
    rootDirection PUnit.{1} (k b) (unitaryBlockSingletonRootEquiv a b t)
  have hdirections :
      (fun j ↦ e.toContinuousLinearMap (unitaryBlockRootDirection a (r j))) =
        fun j ↦ Pi.single (r j).1 (v (r j).1 (r j).2) :=
    funext fun j ↦ unitaryBlockSingletonAngleEquiv_rootDirection a (r j)
  change iteratedFDeriv ℝ N g (e x)
    (fun j ↦ e.toContinuousLinearMap (unitaryBlockRootDirection a (r j))) = _
  rw [hdirections]
  let d (b : B) := (collisionRoots PUnit.{1} (k b) 0).equivFin.symm.trans
    (unitaryBlockSingletonRootEquiv a b).symm
  have hd (b : B) : v b ∘ d b = fun j ↦
      rootDirection PUnit.{1} (k b) ((collisionRoots PUnit.{1} (k b) 0).equivFin.symm j) := by
    funext j
    simp [v, d]
  simpa only [hd, collisionDerivative] using
    Langlands.Analysis.iteratedFDeriv_pi_product_of_sigma hs f hf v r d hx

end Langlands.RealReductive

import Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction

/-! # A quasi-split completion splits at every place above

Proof of `QuasiSplitIsSplitAtStatement`. At a finite place `v` of the totally real
field `E`, Clozel's maximal-Witt model is an isomorphism `E_v ⊗_E A ≅ M_n(E_v ⊗_E K)`
carrying the completed centre to the scalar matrices. At a place `w` of `K` above `v`,
the evaluation `E_v ⊗_E K → K_w` is surjective, since it is a coordinate of the
surjective canonical map `E_v ⊗_E K → ∏_{w' | v} K_{w'}`. Composing the model with the
entrywise evaluation gives a `K`-algebra map `A → M_n(K_w)`; its `K_w`-linear extension
`K_w ⊗_K A → M_n(K_w)` is surjective, and both sides have dimension `n²` over `K_w`.
-/

noncomputable section

universe u v w

set_option autoImplicit false

namespace Langlands.Shimura.FiniteUnitary

open NumberField _root_.Algebra Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

section CompletedCenter

variable {E : Type u} {K : Type v} [Field E] [NumberField E] [Field K] [NumberField K]
  [Algebra E K]

/-- The evaluation of the completed centre at a place `w` above `v` is the `w`-coordinate
of the canonical map `E_v ⊗_E K → ∏_{w' | v} K_{w'}`. -/
theorem completedCenterMap_eq_finiteTensorMap_apply (v : Langlands.Global.FinitePlace E)
    (w : Langlands.Global.FinitePlace K) [w.asIdeal.LiesOver v.asIdeal]
    (z : LocalCenter E K v) :
    completedCenterMap E K v w z = finiteTensorMap (L := K) v z ⟨w, inferInstance⟩ := by
  induction z using TensorProduct.inductionOn with
  | tmul s k => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The evaluation `E_v ⊗_E K → K_w` at a place `w` above `v` is surjective. -/
theorem completedCenterMap_surjective (v : Langlands.Global.FinitePlace E)
    (w : Langlands.Global.FinitePlace K) [hw : w.asIdeal.LiesOver v.asIdeal] :
    Function.Surjective (completedCenterMap E K v w) := by
  classical
  intro y
  obtain ⟨z, hz⟩ := finiteTensorMap_surjective (L := K) v
    (Pi.single (⟨w, hw⟩ : FinitePlacesAbove K v) y)
  refine ⟨z, ?_⟩
  rw [completedCenterMap_eq_finiteTensorMap_apply, hz, Pi.single_eq_same]

end CompletedCenter

/-- **A quasi-split completion splits above.** If the algebra with involution is the
maximal-Witt model at `v`, then `K_w ⊗_K A ≅ M_n(K_w)` at every place `w` of `K` above
`v`. -/
theorem quasiSplitIsSplitAt : QuasiSplitIsSplitAtStatement.{u, v, w} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ n D v hqs w hw
  obtain ⟨e, he, -⟩ := hqs
  have : FiniteDimensional K A := D.finite
  let f := completedCenterMap E K v w
  -- The `K`-algebra map `A → M_n(K_w)`: the model followed by entrywise evaluation.
  let ψ : A →+* Matrix (Fin n) (Fin n) (FiniteCompletion K w) :=
    (f.mapMatrix.toRingHom.comp e.toAlgHom.toRingHom).comp
      (Algebra.TensorProduct.includeRight : A →ₐ[E] LocalAlgebra E A v).toRingHom
  have hψ (a : A) : ψ a = f.mapMatrix (e (1 ⊗ₜ[E] a)) := rfl
  let φ : A →ₐ[K] Matrix (Fin n) (Fin n) (FiniteCompletion K w) :=
    { ψ with
      commutes' := fun k => by
        change ψ (algebraMap K A k) = _
        have h1 : (1 : FiniteCompletion E v) ⊗ₜ[E] algebraMap K A k =
            localCenterMap E K A v ((1 : FiniteCompletion E v) ⊗ₜ[E] k) := rfl
        rw [hψ, h1, he, AlgHom.mapMatrix_apply, Matrix.scalar_apply,
          Matrix.diagonal_map (map_zero f), Matrix.algebraMap_eq_diagonal]
        congr 1
        funext _
        change completedCenterMap E K v w (1 ⊗ₜ[E] k) = _
        rw [completedCenterMap_tmul, map_one, one_mul]
        rfl }
  have hφ (a : A) : φ a = f.mapMatrix (e (1 ⊗ₜ[E] a)) := rfl
  -- Its `K_w`-linear extension.
  let Φ : CompletedAlgebra K A w →ₐ[FiniteCompletion K w]
      Matrix (Fin n) (Fin n) (FiniteCompletion K w) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) φ
      (fun x a => by
        rw [Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left x (φ a))
  -- On the image of `E_v ⊗_E A`, it is the model followed by entrywise evaluation.
  have hΦ (t : LocalAlgebra E A v) :
      Φ (toCompletedAlgebra E K A v w t) = f.mapMatrix (e t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s a =>
      have hsa : s ⊗ₜ[E] a = algebraMap (FiniteCompletion E v) (LocalAlgebra E A v) s *
          (1 ⊗ₜ[E] a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        rfl
      rw [toCompletedAlgebra_tmul]
      simp only [Φ]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, hsa, map_mul, map_mul, AlgEquiv.commutes, AlgHom.commutes, ← hφ,
        IsScalarTower.algebraMap_apply (FiniteCompletion E v) (FiniteCompletion K w)
          (Matrix (Fin n) (Fin n) (FiniteCompletion K w))]
      rfl
  have hsurj : Function.Surjective Φ := by
    intro M
    have hf := completedCenterMap_surjective v w
    refine ⟨toCompletedAlgebra E K A v w (e.symm (M.map (Function.surjInv hf))), ?_⟩
    rw [hΦ, AlgEquiv.apply_symm_apply, AlgHom.mapMatrix_apply, Matrix.map_map]
    exact Matrix.ext fun i j => Function.surjInv_eq hf (M i j)
  have hfinrank : Module.finrank (FiniteCompletion K w) (CompletedAlgebra K A w) =
      Module.finrank (FiniteCompletion K w) (Matrix (Fin n) (Fin n) (FiniteCompletion K w)) := by
    rw [Module.finrank_baseChange, D.dimension, Module.finrank_matrix, Module.finrank_self,
      Fintype.card_fin, sq, mul_one]
  have hinj : Function.Injective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank
      (f := Φ.toLinearMap)).mpr hsurj
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩⟩

end Langlands.Shimura.FiniteUnitary

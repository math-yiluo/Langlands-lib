import Langlands.Algebra.HarishChandra.LieRootChart
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Uniqueness of Cartan coordinates under formal inner conjugation
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart

open scoped Matrix TensorProduct

variable {k L V ι A : Type*} [Field k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra k A]

/-- Scalar extension preserves the property that the adjoint and the
central projection jointly distinguish elements. -/
theorem eq_of_adjointMatrix_of_projection (b : Module.Basis ι k L) (τ : L →ₗ[k] V)
    (hτ : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (x y : A ⊗[k] L)
    (had : adjointMatrix (b.baseChange A) x = adjointMatrix (b.baseChange A) y)
    (hπ : τ.baseChange A x = τ.baseChange A y) : x = y := by
  let J : L →ₗ[k] V × (ι → L) :=
    τ.prod (LinearMap.pi fun j => -(LieAlgebra.ad k L (b j)))
  have hJ : LinearMap.ker J = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    apply hτ p _ (congrArg Prod.fst hp)
    have hpb (j : ι) : ⁅p, b j⁆ = 0 := by
      have h := congrFun (congrArg Prod.snd hp) j
      change -⁅b j, p⁆ = 0 at h
      simpa only [lie_skew p (b j)] using h
    intro q
    have hz : LieAlgebra.ad k L p = 0 := b.ext fun j => hpb j
    exact LinearMap.congr_fun hz q
  obtain ⟨K, hK⟩ := J.exists_leftInverse_of_injective hJ
  have hKA : Function.LeftInverse (K.baseChange A) (J.baseChange A) := by
    intro p
    have h := congrArg (LinearMap.baseChange A) hK
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at h
    exact LinearMap.congr_fun h p
  apply hKA.injective
  let E := (TensorProduct.prodRight k A A V (ι → L)).trans
    ((LinearEquiv.refl A (A ⊗[k] V)).prodCongr (TensorProduct.piRight k A A fun _ : ι => L))
  have hE (p : A ⊗[k] L) :
      E (J.baseChange A p) = (τ.baseChange A p, fun j => ⁅p, (b.baseChange A) j⁆) := by
    induction p using TensorProduct.inductionOn with
    | tmul a p =>
        ext j
        · rfl
        · simp [E, J, TensorProduct.piRightHom_tmul, Module.Basis.baseChange_apply,
            LieAlgebra.ad_apply]
    | add p q hp hq =>
        simp only [map_add, hp, hq, add_lie, Prod.mk_add_mk, Pi.add_def]
  apply E.injective
  rw [hE, hE, hπ]
  congr 1
  funext j
  have hAd := (LinearMap.toMatrix (b.baseChange A) (b.baseChange A)).injective had
  exact LinearMap.congr_fun hAd _

/-- A central projection which kills brackets still kills brackets after
extending scalars. -/
theorem baseChange_projection_lie (τ : L →ₗ[k] V)
    (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0) (x y : A ⊗[k] L) :
    τ.baseChange A ⁅x, y⁆ = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
      induction y using TensorProduct.inductionOn with
      | tmul b y => simp [hτ]
      | add y z hy hz => simp [lie_add, hy, hz]
  | add x z hx hz => simp [add_lie, hx, hz]

/-- Two Cartan arcs carried to the same arc by inner conjugations with
identity constant terms agree. The adjoint detects their derived parts,
and the central projection detects the remaining coordinates. -/
theorem eq_of_conjugate_cartan_arcs (b : Module.Basis ι k L) (τ : L →ₗ[k] V)
    (hτ : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    {x y : PowerSeries A ⊗[k] L}
    (F G : (PowerSeries A ⊗[k] L) ≃ₗ⁅PowerSeries A⁆ (PowerSeries A ⊗[k] L))
    (hxy : F x = G y)
    (hF : ∀ z j, PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr (F z) j) =
      PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr z j))
    (hG : ∀ z j, PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr (G z) j) =
      PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr z j))
    (hFτ : τ.baseChange (PowerSeries A) (F x) = τ.baseChange (PowerSeries A) x)
    (hGτ : τ.baseChange (PowerSeries A) (G y) = τ.baseChange (PowerSeries A) y)
    (a d : ι → PowerSeries A)
    (ha : adjointMatrix (b.baseChange (PowerSeries A)) x = Matrix.diagonal a)
    (hd : adjointMatrix (b.baseChange (PowerSeries A)) y = Matrix.diagonal d) : x = y := by
  let E := F.trans G.symm
  have he : E x = y := by
    change G.symm (F x) = y
    rw [hxy, G.symm_apply_apply]
  have heC z j : PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr (E z) j) =
      PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr z j) := by
    rw [← hG (E z) j]
    change PowerSeries.constantCoeff ((b.baseChange (PowerSeries A)).repr (G (G.symm (F z))) j) = _
    rw [G.apply_symm_apply, hF]
  have had := eq_eigenvalues_of_equiv (b.baseChange (PowerSeries A)) E x y he heC a d ha hd
  exact eq_of_adjointMatrix_of_projection b τ hτ x y
    (by rw [ha, hd, had]) (hFτ.symm.trans (congrArg _ hxy |>.trans hGτ))

end Langlands.Algebra.HarishChandra.LieRootChart

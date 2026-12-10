import Langlands.Algebra.HarishChandra.RootChartSpecialization

/-!
# Infinitesimal conjugation of formal Cartan charts
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart.Data

open RootExponentialChart GenericRootArc RootArcLocalization
open scoped Matrix TensorProduct

noncomputable section

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [Fintype ι] [DecidableEq ι] (C : Data k L ι)

local notation "U" => MvPolynomial ι k

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra ℚ A]
  {S : Type*} [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra ℚ S]
  [IsLocalization.Away (denominator C.matrix C.roots C.roots) S]
  {V : Type*} [AddCommGroup V] [Module k V]

local notation "B" => PowerSeries A
local notation "M" => PowerSeries A ⊗[k] L

private theorem eval₂_eq_of_conjugate_arcs
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (q Q : U) {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix (algebraMap U S)) C.exponent C.roots
      (base C.roots (algebraMap U S)) (arc C.roots (algebraMap U S)) z)
    (hQ : Q.eval₂ (PowerSeries.C.comp ((algebraMap U S).comp MvPolynomial.C))
        (arc C.roots (algebraMap U S)) =
      sliceValue C.roots (algebraMap U S) q C.roots z)
    {y y' : ι → B}
    (hy : ∀ i ∈ C.roots, PowerSeries.constantCoeff (y i) = 0)
    (hu : ∀ i ∈ C.roots, IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y)))
    (E : M ≃ₗ⁅B⁆ M) (hyy' : E (C.vector y) = C.vector y')
    (hE : ∀ u j, PowerSeries.constantCoeff ((C.basis.baseChange B).repr (E u) j) =
      PowerSeries.constantCoeff ((C.basis.baseChange B).repr u j))
    (hEτ : ∀ u, τ.baseChange B (E u) = τ.baseChange B u) :
    Q.eval₂ (algebraMap k B) y' = Q.eval₂ (algebraMap k B) y := by
  have heC : PowerSeries.constantCoeff ∘ y' = PowerSeries.constantCoeff ∘ y := by
    funext j
    have h := hE (C.vector y) j
    rw [hyy'] at h
    exact congrArg PowerSeries.constantCoeff (congrFun (C.repr_vector y') j).symm |>.trans
      (h.trans (congrArg PowerSeries.constantCoeff (congrFun (C.repr_vector y) j)))
  have hy' i (hi : i ∈ C.roots) := (congrFun heC i).trans (hy i hi)
  have hu' i (hi : i ∈ C.roots) : IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y')) :=
    heC.symm ▸ hu i hi
  obtain ⟨w, v, hw, hv, hF, hq⟩ := C.exists_cartanArc_of_polynomial q Q hz hQ y hy hu
  obtain ⟨w', v', hw', hv', hG, hq'⟩ := C.exists_cartanArc_of_polynomial q Q hz hQ y' hy' hu'
  let F := C.chartEquiv v C.roots
  let G := C.chartEquiv v' C.roots
  have hFG : (F.trans E) (C.vector w) = G (C.vector w') := by
    change E (F (C.vector w)) = G (C.vector w')
    rw [hF, hG, hyy']
  have hconstF u j :
      PowerSeries.constantCoeff ((C.basis.baseChange B).repr ((F.trans E) u) j) =
        PowerSeries.constantCoeff ((C.basis.baseChange B).repr u j) :=
    (hE (F u) j).trans (C.chartEquiv_constantCoeff v C.roots (fun i _ => hv i) u j)
  have hprojF : τ.baseChange B ((F.trans E) (C.vector w)) = τ.baseChange B (C.vector w) :=
    (hEτ (F (C.vector w))).trans (C.chartEquiv_projection τ hτ v C.roots (C.vector w))
  have he := eq_of_conjugate_cartan_arcs C.basis τ hsep (F.trans E) G hFG hconstF
    (C.chartEquiv_constantCoeff v' C.roots (fun i _ => hv' i)) hprojF
    (C.chartEquiv_projection τ hτ v' C.roots (C.vector w')) _ _
    (C.adjointMatrix_cartan w hw) (C.adjointMatrix_cartan w' hw')
  rw [hq', hq, C.vector.injective he]

/-- In a square-zero adjoint deformation, the chart identity forces the
polynomial values to agree. -/
theorem eval₂_eq_of_squareZero
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (hsep : ∀ x : L, (∀ y : L, ⁅x, y⁆ = 0) → τ x = 0 → x = 0)
    (q Q : U) {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix (algebraMap U S)) C.exponent C.roots
      (base C.roots (algebraMap U S)) (arc C.roots (algebraMap U S)) z)
    (hQ : Q.eval₂ (PowerSeries.C.comp ((algebraMap U S).comp MvPolynomial.C))
        (arc C.roots (algebraMap U S)) =
      sliceValue C.roots (algebraMap U S) q C.roots z)
    (y : ι → B) (hy : ∀ i ∈ C.roots, PowerSeries.constantCoeff (y i) = 0)
    (hu : ∀ i ∈ C.roots, IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y)))
    (x : L) (δ : B) (hδ : δ ^ 2 = 0) (hδ₀ : PowerSeries.constantCoeff δ = 0) :
    Q.eval₂ (algebraMap k B)
      (y + δ • ((adjointMatrix C.basis x).map (algebraMap k B) *ᵥ y)) =
      Q.eval₂ (algebraMap k B) y := by
  let b := C.basis.baseChange B
  let D := (adjointMatrix C.basis x).map (algebraMap k B)
  let xδ : M := δ ⊗ₜ[k] x
  have hsq := adjoint_tmul_sq_eq_zero C.basis δ hδ x
  let E := innerExp xδ ⟨2, hsq⟩
  have hE (u : M) : E u = u + ⁅xδ, u⁆ := innerExp_apply_of_sq_eq_zero xδ hsq u
  have hB (u : M) (i : ι) : b.repr ⁅xδ, u⁆ i = δ * (D *ᵥ b.repr u) i := by
    have he := LinearMap.toMatrix_mulVec_repr b b (LieAlgebra.ad B M xδ) u
    change adjointMatrix b xδ *ᵥ b.repr u = b.repr ⁅xδ, u⁆ at he
    rw [adjointMatrix_tmul, Matrix.smul_mulVec] at he
    exact (congrFun he i).symm
  apply C.eval₂_eq_of_conjugate_arcs τ hτ hsep q Q hz hQ hy hu E
  · apply b.equivFun.injective
    change (b.repr (E (C.vector y)) : ι → B) =
      b.repr (C.vector (y + δ • (D *ᵥ y)))
    rw [hE, C.repr_vector]
    funext i
    simp only [map_add, Finsupp.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hB]
    rw [show (b.repr (C.vector y) : ι → B) = y from C.repr_vector y]
  · intro u i
    change PowerSeries.constantCoeff (b.repr (E u) i) = PowerSeries.constantCoeff (b.repr u i)
    simp [hE, hB, hδ₀]
  · intro u
    rw [hE, map_add, baseChange_projection_lie τ hτ, add_zero]

end
end Langlands.Algebra.HarishChandra.LieRootChart.Data

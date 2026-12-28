import Langlands.Endoscopy.LieKernel.ChangeAdjoint
import Langlands.Endoscopy.LieKernel.OrdinaryChangeCoordinates

/-! # Transport of geometric classes, rational transversals and ordinary rows -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis MulAction
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]

/-- Move the points of a rational transversal along an equivariant equivalence. -/
theorem move_representatives {U V : Set (Space G)} (O : Orbits G U) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (h : ∀ x, τ x ∈ V ↔ x ∈ U) :
    LieOrbitRepresentatives (rationalPoints G) V (fun i => τ (O.point i)) := by
  refine ⟨fun i => (h _).mpr (O.reps.mem i), ?_, ?_⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := τ.surjective x
    obtain ⟨i, g, hg⟩ := O.reps.covers y ((h _).mp hx)
    exact ⟨i, g, (hτ g _).symm.trans (congrArg τ hg)⟩
  · rintro i j ⟨g, hg⟩
    exact O.reps.separates i j ⟨g, τ.injective ((hτ g _).trans hg)⟩
theorem equivariant_symm (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (g : rationalPoints G) (x : Space G) :
    τ.symm (g • x) = g • τ.symm x := by
  apply τ.injective
  rw [τ.apply_symm_apply, hτ, τ.apply_symm_apply]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

open ChangeAdjoint in
set_option maxHeartbeats 650000 in
/-- Commutation of the adjoint action with the rational linear map extends to
geometric points by density, so the map preserves stable conjugacy. -/
theorem stable_map (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {x y : Space G}
    (h : y ∈ stable G K x) : τ y ∈ stable G K (τ x) := by
  obtain ⟨hred, hD⟩ := reduced_dense hG
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  let c := Lie.finiteCoordinates G
  change adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) x) =
    lieKernelMapLinear G (Algebra.ofId F K) y at hg
  change adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) (τ.toLinearMap x)) =
    lieKernelMapLinear G (Algebra.ofId F K) (τ.toLinearMap y)
  have hxy := congrArg (c.equiv (.of (CommRingCat.of F) K)) hg
  rw [equiv_adjoint, equiv_lieKernelMapLinear, equiv_lieKernelMapLinear] at hxy
  apply (c.equiv (.of (CommRingCat.of F) K)).injective
  rw [equiv_adjoint, equiv_lieKernelMapLinear, equiv_lieKernelMapLinear,
    baseEquiv_apply, baseEquiv_apply, algebraMap_comp_mulVec, algebraMap_comp_mulVec]
  have hcomm := affineMatrix_comm (c := c) hD (τ := τ.toLinearMap) hτ
    (.of (CommRingCat.of F) K) g (baseEquiv c x)
  exact hcomm.trans (congrArg _ hxy)

theorem stable_map_iff (hG : IsConnectedReductive G) (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) (x y : Space G) :
    τ y ∈ stable G K (τ x) ↔ y ∈ stable G K x := by
  refine ⟨fun h => ?_, stable_map hG τ hτ⟩
  simpa only [τ.symm_apply_apply] using stable_map hG τ.symm (equivariant_symm τ hτ) h

variable [CharZero F] {C : OrdinaryContext K G S H}
  {ψ ψ' : UnitaryAdditiveCharacter F}
  {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
  {P' : Kernel G ψ'} {R' : Kernel S ψ'} {Q' : Kernel H ψ'}

/-- Carry a rational image in the quasi-split group along the two changes. -/
theorem imageAt_change (hKC : KernelChangeStatement.{u})
    (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (σ : Space H ≃ₗ[F] Space H)
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    {y : Space H} {z : Space S} (d : C.ImageAt y z) : ∃ z', Nonempty (C.ImageAt (σ y) z') := by
  obtain ⟨τS, hτS, _⟩ := (hKC S ψ ψ' R R' hc.2.1 hc'.2.1).1
  obtain ⟨e, hi, he⟩ := hc.2.2.2.2 d
  obtain ⟨e', hi', he'⟩ := hc'.2.2.2.2 d
  have ee := RegularChart.induces_unique hi' hi
  subst e'
  obtain ⟨hy', hσC⟩ := change_regular_cartan hKC hc.2.2.1 hc'.2.2.1 σ hσ d.Y.regular
  obtain ⟨hz', hτC⟩ := change_regular_cartan hKC hc.2.1 hc'.2.1 τS hτS d.Z.regular
  have hyz : (e ⟨y, self_mem_cartan y⟩).val = z := RegularChart.induces_self hi d.point
  have hσy := hσC y (self_mem_cartan y)
  have hH := cartan_intertwine Q Q' R R' σ τS hσ hτS d.Z.regular e he.1 he'.1
    ⟨y, self_mem_cartan y⟩ hσy (by rw [hyz]; exact hτC _ (self_mem_cartan _))
  rw [hyz] at hH
  obtain ⟨t, ht, hz⟩ := RegularChart.induces_move hi hσy hH
  exact ⟨τS z, ⟨⟨d.Y.move hy' t ht, d.Z.move hz' _ hz, d.a, d.admissible, rfl⟩⟩⟩

end Langlands.Endoscopy.LieKernel

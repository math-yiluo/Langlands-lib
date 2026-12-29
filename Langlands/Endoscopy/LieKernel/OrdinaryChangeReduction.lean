import Langlands.Endoscopy.LieKernel.OrdinaryChangeSums
import Langlands.Endoscopy.LieKernel.ChangeProof

/-! # Reduction of ordinary invariance to kernel change and geometric comparison -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {D : OrdinaryData G H}
  {ψ ψ' : UnitaryAdditiveCharacter F}
  {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
  {P' : Kernel G ψ'} {R' : Kernel S ψ'} {Q' : Kernel H ψ'}

omit [CharZero F] in
theorem pairing_change_symm (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (v w : Space G) : ψ.complex (P.pairing.form v w) = ψ'.complex (P'.pairing.form v (τ.symm w)) := by
  rw [hτ, τ.apply_symm_apply]

set_option maxHeartbeats 750000 in
/-- Transfer the ordinary comparison to the second pair of kernels. -/
theorem ordinaryComparison_change (hKC : KernelChangeStatement.{u}) (hW : WeilRootChangeStatement.{u})
    (hU : RelativeValueUniqueStatement.{u}) (hI : OrdinaryRationalImagesStatement.{u})
    (hG : IsConnectedReductive G) (hS : IsConnectedReductive S) (hH : IsConnectedReductive H)
    (hgeo : OrdinaryGeometry C D) (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (h : OrdinaryComparison K D P Q) : OrdinaryComparison K D P' Q' := by
  intro y hy z hz
  refine ⟨(h y hy z hz).1, fun A => ?_⟩
  by_cases himg : ∃ u w, Nonempty (C.ImageAt u w)
  · obtain ⟨-, hrows, hstable⟩ := hI G S H hG hS hH C ψ P R Q hc himg
    obtain ⟨w, ⟨d⟩⟩ := (hrows y).mp (hgeo.1 ▸ hy)
    obtain ⟨hτex, hτall⟩ := hKC G ψ ψ' P P' hc.1 hc'.1
    obtain ⟨τ, hτ, -⟩ := hτex
    obtain ⟨hσex, hσall⟩ := hKC H ψ ψ' Q Q' hc.2.2.1 hc'.2.2.1
    obtain ⟨σ, hσ, -⟩ := hσex
    have hrow : σ y ∈ D.rows := by
      rw [hgeo.1, hrows]
      exact imageAt_change hKC hc hc' σ hσ d
    have him (x) : D.image (σ y) (τ x) ↔ D.image y x := by
      refine ⟨fun hx => ?_, fun hx =>
        (delta_change hKC hW hU hI hG hS hH hgeo hc hc' τ σ hτ hσ hx).1⟩
      have hb := (delta_change hKC hW hU hI hG hS hH hgeo hc' hc τ.symm σ.symm
        (pairing_change_symm τ hτ) (pairing_change_symm σ hσ) hx).1
      rwa [σ.symm_apply_apply, τ.symm_apply_apply] at hb
    exact ordinaryAt_change hKC hH hgeo hc hc' τ σ hτ hσ (hτall τ hτ).1 (hσall σ hσ).1 him
      (fun _ hx => (delta_change hKC hW hU hI hG hS hH hgeo hc hc' τ σ hτ hσ hx).2)
      d (hstable y w d) hz A (h _ hrow z hz).2
  · exact ordinaryAt_of_no_image hgeo himg A

/-- The same change argument with the two sets of data interchanged gives the converse. -/
theorem ordinaryChange_of (hW : WeilRootChangeStatement.{u})
    (hU : RelativeValueUniqueStatement.{u}) (hI : OrdinaryRationalImagesStatement.{u}) :
    OrdinaryChangeStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ hG hS hH C D hgeo ψ ψ' P R Q P' R' Q' hc hc'
  refine ⟨⟨ordinaryComparison_change kernelChange hW hU hI hG hS hH hgeo hc hc',
    ordinaryComparison_change kernelChange hW hU hI hG hS hH hgeo hc' hc⟩, ?_⟩
  intro τ σ hτ hσ y x h
  exact (delta_change kernelChange hW hU hI hG hS hH hgeo hc hc' τ σ hτ hσ h).2

end Langlands.Endoscopy.LieKernel

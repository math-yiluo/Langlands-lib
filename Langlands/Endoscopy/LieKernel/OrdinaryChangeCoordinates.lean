import Langlands.Endoscopy.LieKernel.OrdinaryChangeTransport
import Langlands.Endoscopy.LieKernel.OrdinaryChangeCartan
import Langlands.Endoscopy.LieKernel.Change

/-! # Coordinates of the changed points on the tori of a diagram -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- For a pair of kernels related by a linear change `τ` of character, `τ` keeps a regular
point regular and preserves its centralizer. -/
theorem change_regular_cartan (hKC : KernelChangeStatement.{u}) {ψ ψ' : UnitaryAdditiveCharacter F}
    {P : Kernel G ψ} {P' : Kernel G ψ'} (hP : P.IsKernel) (hP' : P'.IsKernel)
    (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    {x : Space G} (hx : Regular G x) :
    Regular G (τ x) ∧ ∀ v ∈ Cartan G x, τ v ∈ Cartan G x := by
  obtain ⟨-, h⟩ := hKC G ψ ψ' P P' hP hP'
  obtain ⟨-, r, hr, -⟩ := h τ hτ
  obtain ⟨hreg, -, -, ⟨e, he, -⟩, -⟩ := hr x hx
  refine ⟨hreg, fun v hv => ?_⟩
  rw [← he ⟨v, hv⟩]
  exact (e ⟨v, hv⟩).property

/-- The changed points of a diagram have coordinates on its tori, with a common image in `S`
under the change of character `τS` of `S`. -/
theorem exists_transport_coordinates (hKC : KernelChangeStatement.{u})
    {C : LieTrace.OrdinaryContext K G S H} {ψ ψ' : UnitaryAdditiveCharacter F}
    {P : Kernel G ψ} {R : Kernel S ψ} {Q : Kernel H ψ}
    {P' : Kernel G ψ'} {R' : Kernel S ψ'} {Q' : Kernel H ψ'}
    (hc : C.Compatible P R Q) (hc' : C.Compatible P' R' Q')
    (τ : Space G ≃ₗ[F] Space G) (σ : Space H ≃ₗ[F] Space H) (τS : Space S ≃ₗ[F] Space S)
    (hτ : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hσ : ∀ v w, ψ'.complex (Q'.pairing.form v w) = ψ.complex (Q.pairing.form v (σ w)))
    (hτS : ∀ v w, ψ'.complex (R'.pairing.form v w) = ψ.complex (R.pairing.form v (τS w)))
    {y : Space H} {x : Space G} (d : C.Diagram y x) :
    ∃ (_ : Regular G (τ x)) (_ : Regular H (σ y)) (_ : Regular S (τS d.z))
      (tG : lieKernel d.X.T.toGrp F) (_ : Lie.targetMap d.X.i F tG = (τ x).toMul)
      (tH : lieKernel d.target.Y.T.toGrp F) (_ : Lie.targetMap d.target.Y.i F tH = (σ y).toMul),
      Lie.targetMap d.target.Z.i F
          (Lie.targetMap (CommGroupScheme.groupHom d.b.hom) F tG) = (τS d.z).toMul ∧
      Lie.targetMap d.target.Z.i F
          (Lie.targetMap (CommGroupScheme.groupHom d.target.a.hom) F tH) = (τS d.z).toMul := by
  obtain ⟨hP, hR, hQ, hcG, hcH⟩ := hc
  obtain ⟨hP', hR', hQ', hcG', hcH'⟩ := hc'
  obtain ⟨eG, hindG, hcompG⟩ := hcG d.X d.target.Z d.b d.lift d.inner
  obtain ⟨eG', hindG', hcompG'⟩ := hcG' d.X d.target.Z d.b d.lift d.inner
  obtain ⟨eH, hindH, hcompH⟩ := hcH d.target
  obtain ⟨eH', hindH', hcompH'⟩ := hcH' d.target
  have hGG : eG' = eG := RegularChart.induces_unique hindG' hindG
  have hHH : eH' = eH := RegularChart.induces_unique hindH' hindH
  rw [hGG] at hcompG'
  rw [hHH] at hcompH'
  have hz := d.target.Z.regular
  obtain ⟨hx', hτC⟩ := change_regular_cartan hKC hP hP' τ hτ d.X.regular
  obtain ⟨hy', hσC⟩ := change_regular_cartan hKC hQ hQ' σ hσ d.target.Y.regular
  obtain ⟨hz', hτSC⟩ := change_regular_cartan hKC hR hR' τS hτS hz
  have hxz : (eG ⟨x, self_mem_cartan x⟩).val = d.z :=
    RegularChart.induces_self hindG d.point
  have hyz : (eH ⟨y, self_mem_cartan y⟩).val = d.z :=
    RegularChart.induces_self hindH d.target.point
  have hτx := hτC x (self_mem_cartan x)
  have hσy := hσC y (self_mem_cartan y)
  have hG := cartan_intertwine P P' R R' τ τS hτ hτS hz eG hcompG.1 hcompG'.1
    ⟨x, self_mem_cartan x⟩ hτx (by rw [hxz]; exact hτSC _ (self_mem_cartan _))
  have hH := cartan_intertwine Q Q' R R' σ τS hσ hτS hz eH hcompH.1 hcompH'.1
    ⟨y, self_mem_cartan y⟩ hσy (by rw [hyz]; exact hτSC _ (self_mem_cartan _))
  rw [hxz] at hG
  rw [hyz] at hH
  obtain ⟨tG, htG, hzG⟩ := RegularChart.induces_move hindG hτx hG
  obtain ⟨tH, htH, hzH⟩ := RegularChart.induces_move hindH hσy hH
  exact ⟨hx', hy', hz', tG, htG, tH, htH, hzG, hzH⟩

end Langlands.Endoscopy.LieKernel

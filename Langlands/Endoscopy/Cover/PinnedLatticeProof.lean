import Langlands.Endoscopy.Cover.PinnedLattice
import Langlands.Endoscopy.Cover.PinnedDualGroupLSplitting
import Langlands.Endoscopy.Rigid.RefinementExistsProof
import Langlands.Endoscopy.Data.CorootRestriction
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Simple coroots lift to a Galois permuted basis -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open GroupScheme Rigid LocalDuality TransferFactor

universe u

private theorem lift_basis {I X Y N : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup N] (P : RootPairing I ℤ X Y) (b : P.Base)
    (f : N →ₗ[ℤ] Y) (hi : Function.Injective f)
    (hr : LinearMap.range f = P.corootSpan ℤ) :
    ∃ e : Module.Basis b.support ℤ N, ∀ i : b.support, f (e i) = P.coroot i := by
  let v : b.support → Y := fun i => P.coroot i
  have hv : LinearIndependent ℤ v := b.linearIndepOn_coroot
  have he : Submodule.span ℤ (Set.range v) = LinearMap.range f := by
    have him : Set.range v = P.coroot '' b.support := by
      ext y
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩,
        fun ⟨i, hi, hy⟩ => ⟨⟨i, hi⟩, hy⟩⟩
    rw [him, b.span_coroot_support, hr]
  let c := (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ he)
  refine ⟨c.map (LinearEquiv.ofInjective f hi).symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofInjective_symm_apply]
  simp [c, v]

private theorem perm_of_basis {I N Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup N] (τ : Representation ℤ Γ N) (e : Module.Basis I ℤ N)
    (hl : IsLocallyConstant τ) (hp : ∀ σ i, ∃ j, τ σ (e i) = e j) :
    ∃! π : Γ →* Equiv.Perm I, IsLocallyConstant π ∧ ∀ σ i, τ σ (e i) = e (π σ i) := by
  choose p h using hp
  have h1 (i) : p 1 i = i := by
    apply e.injective
    rw [← h, map_one, Module.End.one_apply]
  have hm (σ δ i) : p (σ * δ) i = p σ (p δ i) := by
    apply e.injective
    rw [← h, map_mul, Module.End.mul_apply, h, h]
  let π : Γ →* Equiv.Perm I :=
    { toFun := fun σ =>
        { toFun := p σ
          invFun := p σ⁻¹
          left_inv := fun i => by rw [← hm, inv_mul_cancel, h1]
          right_inv := fun i => by rw [← hm, mul_inv_cancel, h1] }
      map_one' := Equiv.ext h1
      map_mul' := fun σ δ => Equiv.ext (hm σ δ) }
  refine ⟨π, ⟨?_, h⟩, ?_⟩
  · rw [IsLocallyConstant.iff_eventually_eq] at hl ⊢
    intro σ
    filter_upwards [hl σ] with δ hδ
    exact Equiv.ext fun i => e.injective ((h δ i).symm.trans (by rw [hδ]; exact h σ i))
  · intro π' hπ'
    exact MonoidHom.ext fun σ => Equiv.ext fun i =>
      e.injective ((hπ'.2 σ i).symm.trans (h σ i))

theorem pinnedLattice : PinnedLatticeStatement.{u} := by
  intro F K _ _ _ _ H _ _ hH d hd
  let a := pinnedChoice d hH
  let R := d.toSplitPinning.rootDatum
  let b := d.toSplitPinning.base
  let f := scLatticeMap F K H a
  have hi : Function.Injective f.toLinearMap := a.corootMap_injective K
  have hr : LinearMap.range f.toLinearMap = R.corootSpan ℤ :=
    a.corootImage_eq_corootSpan hH (P := d.rootDatum) d.isRootDatum
  obtain ⟨e, he⟩ := lift_basis R b f.toLinearMap hi hr
  refine ⟨hi, pinnedProjection_surjective d hH, (ker_pinnedProjection d hH).trans hr.symm,
    isLocallyConstant_torusAction F K a.torus a.isMaximal.1, e, ⟨he, ?_⟩, ?_⟩
  · refine perm_of_basis _ e (isLocallyConstant_torusAction F K a.scTorus a.scPreimage_isTorus)
      (fun σ i => ?_)
    obtain ⟨j, hj, hj'⟩ := hd.coroot_mem σ⁻¹ i.property
    rw [inv_inv] at hj'
    refine ⟨⟨j, hj⟩, hi ?_⟩
    exact (a.corootMap_galois K σ (e i)).symm.trans
      ((congrArg (torusAction F K a.torus σ) (he i)).trans (hj'.trans (he ⟨j,hj⟩).symm))
  · intro e' he'
    exact DFunLike.ext _ _ fun i => hi ((he'.1 i).trans (he i).symm)

end Langlands.Endoscopy.Cover

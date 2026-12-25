import Langlands.Stabilization.Global.HeckeTwist

/-! # Transport of the ordinary discrete coefficients under weighted pullback -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Geometric Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global

universe w u

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

namespace HeckeTwist

/-- Unitarily conjugate operators have the same trace. -/
theorem Conjugate.trace_eq {E E' : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E] [CompleteSpace E']
    {U : E →L[ℂ] E} {V : E' →L[ℂ] E'} (h : Conjugate U V) :
    operatorTrace V = operatorTrace U := by
  obtain ⟨ht, e, rfl⟩ := h
  exact operatorTrace_isometryConj e U ht

/-- Matched inducing terms have the same coefficient at the matched classes. -/
theorem Term.coefficient_eq {H H' : Type} [Group H] [TopologicalSpace H] [Group H']
    [TopologicalSpace H'] {D : TraceTerm.{0,0} H} {D' : TraceTerm.{0,0} H'}
    {π : UnitaryClass.{0,0} H} {π' : UnitaryClass.{0,0} H'} (h : Term D D' π π') :
    D'.coefficient π' = D.coefficient π := by
  by_cases hπ : π ∈ Set.range D.classOf
  · obtain ⟨j, rfl⟩ := hπ
    obtain ⟨k, rfl⟩ := h.1.mp ⟨j, rfl⟩
    rw [TraceTerm.coefficient_classOf, TraceTerm.coefficient_classOf]
    exact (h.2 j k rfl rfl).trace_eq
  · rw [D.coefficient_zero hπ, D'.coefficient_zero fun h' => hπ (h.1.mpr h')]

variable {F : Type} [Field F] [NumberField F] {X X' : HeckeStage F}
  {Y : Site.{w} F} {Y' : Site.{u} F} {C : HeckeComponent Y X} {C' : HeckeComponent Y' X'}
  {T : HeckeTwist X X'} {t : ℝ}

/-- The discrete coefficients agree on paired classes. -/
theorem Spectral.aDisc_classes (R : T.Spectral C C' t) (π : Fibre C t) :
    C'.part.data.aDisc (R.classes π).val = C.part.data.aDisc π.val := by
  unfold DiscreteData.aDisc TraceFamily.coefficient
  refine (Fintype.sum_equiv R.index _ _ fun i => ?_).symm
  rw [R.weight i, (R.terms i π).coefficient_eq]

/-- The pairing of classes restricts to the nonzero supports. -/
theorem Spectral.exists_supportEquiv (R : T.Spectral C C' t) :
    ∃ e : C.part.support t ≃ C'.part.support t, ∀ π, ∀ b : Fibre C t,
      π.val = b.val → (e π).val = (R.classes b).val := by
  have hfib (π : C.part.support t) : π.val ∈ C.part.data.atRadius t ∧
      π.val.HasCharacter C.part.A.onKernel :=
    ⟨((C.part.mem_support t _).mp π.property).1.1, ((C.part.mem_support t _).mp π.property).2⟩
  have hfib' (π : C'.part.support t) : π.val ∈ C'.part.data.atRadius t ∧
      π.val.HasCharacter C'.part.A.onKernel :=
    ⟨((C'.part.mem_support t _).mp π.property).1.1, ((C'.part.mem_support t _).mp π.property).2⟩
  have hmem (b : Fibre C t) (hb : C.part.data.aDisc b.val ≠ 0) :
      (R.classes b).val ∈ C'.part.support t :=
    (C'.part.mem_support t _).mpr ⟨⟨(R.classes b).property.1, by
      rw [R.aDisc_classes]; exact hb⟩, (R.classes b).property.2⟩
  have hmem' (b : Fibre C' t) (hb : C'.part.data.aDisc b.val ≠ 0) :
      (R.classes.symm b).val ∈ C.part.support t :=
    (C.part.mem_support t _).mpr ⟨⟨(R.classes.symm b).property.1, by
      rw [← R.aDisc_classes, R.classes.apply_symm_apply]; exact hb⟩,
      (R.classes.symm b).property.2⟩
  refine ⟨{
    toFun := fun π => ⟨_, hmem ⟨π.val, hfib π⟩
      ((C.part.mem_support t _).mp π.property).1.2⟩
    invFun := fun π => ⟨_, hmem' ⟨π.val, hfib' π⟩
      ((C'.part.mem_support t _).mp π.property).1.2⟩
    left_inv := fun π => Subtype.ext (by
      simp only [Subtype.coe_eta, Equiv.symm_apply_apply])
    right_inv := fun π => Subtype.ext (by
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply]) }, ?_⟩
  intro π b h
  obtain rfl : (⟨π.val, hfib π⟩ : Fibre C t) = b := Subtype.ext h
  rfl

/-- The invariant distributions agree after weighted pullback. -/
theorem Spectral.invariant_comp (hC : HeckeComponentStatement.{w})
    (hC' : HeckeComponentStatement.{u}) (R : T.Spectral C C' t)
    (e : C.part.support t ≃ C'.part.support t)
    (he : ∀ π, ∀ b : Fibre C t, π.val = b.val → (e π).val = (R.classes b).val) :
    (C'.invariant t).comp T.pull = C.invariant t := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨g, g', hg, hge, hg', hge', hconj⟩ := R.operators f
  have h := ((hC C f).2.2.1 t).1 g hg hge
  have h' := ((hC' C' (T.pull f)).2.2.1 t).1 g' hg' hge'
  have hs : HasSum (fun π : C.part.support t => C'.part.data.aDisc (e π).val *
      (e π).val.character C'.part.dg g'.val) (C.invariant t f) := by
    convert h.2 using 1
    funext π
    have hm := (C.part.mem_support t _).mp π.property
    let b : Fibre C t := ⟨π.val, hm.1.1, hm.2⟩
    rw [he π b rfl, R.aDisc_classes b]
    exact congrArg (fun z => C.part.data.aDisc π.val * z) (hconj b hm.1.2).trace_eq
  rw [LinearMap.comp_apply]
  exact h'.2.unique (e.hasSum_iff.mp hs)

end HeckeTwist

/-- Coefficient transport, the bijection of nonzero supports and equality of
the invariant distributions after weighted pullback. -/
theorem heckeTwist : HeckeTwistStatement.{w, u} := by
  intro hC hC' F _ _ X X' Y Y' C C' T t R
  obtain ⟨e, he⟩ := R.exists_supportEquiv
  exact ⟨R.aDisc_classes, ⟨e, he⟩, R.invariant_comp hC hC' e he⟩

end Langlands.Stabilization.Global

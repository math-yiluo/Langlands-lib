import Langlands.Stabilization.Local.ExactCompletion
import Langlands.Stabilization.Local.RealizeExtensionProof
import Langlands.Stabilization.Local.DecompositionBaseProof
import Langlands.Stabilization.Local.LocalSubfieldProof
import Langlands.Global.Arithmetic.HarrisProposition48CompletionComparison

/-! # Exact realization of a local Galois extension over a decomposition field -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global
open Langlands.Global.Harris Langlands.Global.Harris.MackeyCompletion
open scoped NumberField.LiesOver Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Local.ExactCompletion

universe u v

private theorem local_image {A B C : Type u} {S : Type v}
    [Field A] [Field B] [Field C] [Field S]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra A S] [IsGalois A S] (b : B ≃ₐ[A] A) (ι : S →ₐ[A] C) :
    ∃ R : IntermediateField B C, IsGalois B R ∧
      Module.finrank B R = Module.finrank A S ∧
      (∀ z : C, z ∈ R ↔ z ∈ Set.range ι) ∧
      ∃ e : R ≃+* S, (∀ x : B, e (algebraMap B R x) = algebraMap A S (b x)) ∧
        ∀ z : R, ι (e z) = z.val := by
  let : Algebra B S := ((algebraMap A S).comp b.toRingEquiv.toRingHom).toAlgebra
  let j : S →ₐ[B] C := {
    ι.toRingHom with
    commutes' := by
      intro x
      change ι (algebraMap A S (b x)) = algebraMap B C x
      rw [ι.commutes, IsScalarTower.algebraMap_apply A B C]
      have h : algebraMap A B (b x) = x := by
        apply b.injective
        rw [b.commutes]
        rfl
      rw [h] }
  let e := j.equivFieldRange
  have hcomp : (algebraMap B j.fieldRange).comp b.symm.toRingEquiv.toRingHom =
      e.toRingEquiv.toRingHom.comp (algebraMap A S) := by
    apply RingHom.ext
    intro x
    change algebraMap B j.fieldRange (b.symm x) = e (algebraMap A S x)
    rw [← e.commutes]
    change e (algebraMap A S (b (b.symm x))) = _
    rw [b.apply_symm_apply]
  refine ⟨j.fieldRange, IsGalois.of_equiv_equiv (f := b.symm.toRingEquiv)
    (g := e.toRingEquiv) hcomp,
    (Algebra.finrank_eq_of_equiv_equiv b.symm.toRingEquiv e.toRingEquiv hcomp).symm,
    fun _ => Iff.rfl, e.symm.toRingEquiv, fun x => e.symm.commutes x, ?_⟩
  intro z
  exact congrArg Subtype.val (e.apply_symm_apply z)

section Automorphisms

variable {A B : Type u} {U S : Type*} [Field A] [Field B] [Field U] [Field S]
  [Algebra B U] [Algebra A S]
  (b : B ≃+* A) (e : U ≃+* S)
  (h : ∀ x : B, e (algebraMap B U x) = algebraMap A S (b x))

include h in
private theorem inverse_base (x : A) :
    e.symm (algebraMap A S x) = algebraMap B U (b.symm x) := by
  apply e.injective
  rw [e.apply_symm_apply, h, b.apply_symm_apply]

private def conjugate (g : U ≃ₐ[B] U) : S ≃ₐ[A] S :=
  { e.symm.trans (g.toRingEquiv.trans e) with
    commutes' := by
      intro x
      change e (g (e.symm (algebraMap A S x))) = _
      rw [inverse_base b e h, g.commutes, h, b.apply_symm_apply] }

private def transport : (U ≃ₐ[B] U) ≃* (S ≃ₐ[A] S) where
  toFun := conjugate b e h
  invFun := conjugate b.symm e.symm (inverse_base b e h)
  left_inv g := by
    ext x
    change e.symm (e (g (e.symm (e x)))) = g x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv g := by
    ext x
    change e (e.symm (g (e (e.symm x)))) = g x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' g k := by
    ext x
    change e (g (k (e.symm x))) = e (g (e.symm (e (k (e.symm x)))))
    rw [e.symm_apply_apply]

end Automorphisms

private theorem compare_actions {K L : Type u} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (t : FinitePlace K) (q : FinitePlacesAbove L t) (hq : Subsingleton (FinitePlacesAbove L t))
    {A : Type u} {S : Type v} [Field A] [Field S] [Algebra A S]
    (b : FiniteCompletion K t ≃+* A) (e : FiniteCompletion L q.val ≃+* S)
    (h : ∀ x : FiniteCompletion K t, e (algebraMap _ _ x) = algebraMap A S (b x)) :
    ∃ π : (L ≃ₐ[K] L) ≃* (S ≃ₐ[A] S),
      ∀ g x, π g (e (algebraMap L _ x)) = e (algebraMap L _ (g x)) := by
  have hu : HasUniquePlaceAbove L t := fun a c ha hc =>
    congrArg Subtype.val (hq.elim (⟨a, ha⟩ : FinitePlacesAbove L t) ⟨c, hc⟩)
  let d := autEquiv t q.val hu
  refine ⟨d.symm.trans (transport b e h), ?_⟩
  intro g x
  change e (d.symm g (e.symm (e (algebraMap L _ x)))) = _
  rw [e.symm_apply_apply]
  have hh := autEquiv_apply t q.val hu (d.symm g) x
  rw [show autEquiv t q.val hu (d.symm g) = g from d.apply_symm_apply g] at hh
  exact congrArg e hh.symm

set_option maxHeartbeats 800000 in
theorem realize : Statement.{u, v} := by
  intro F Ω _ _ _ _ _ p E S _ _ _ _
  obtain ⟨N, hN, hι⟩ := RealizeExtension.realize p E S
  let := NumberField.of_module_finite F N
  refine ⟨N, hN, ?_⟩
  intro w
  let K := decompositionField p w.val
  obtain ⟨ι⟩ := hι w
  obtain ⟨t, hwt, ⟨b⟩, ht⟩ := (DecompositionBase.restrict F N).1 p w
  obtain ⟨R, hR, hdeg, hmem, e, hb, he⟩ := local_image b ι
  obtain ⟨L, _, _, _, _, _, _, q, hwq, hq, hdeg', hmem', a, ha⟩ :=
    (LocalSubfield.descend K N).1 t.val ⟨w.val, hwt⟩ ht R
  let j := a.toRingEquiv.trans e
  have hj : ∀ x : FiniteCompletion K t.val, j (algebraMap _ _ x) =
      algebraMap (FiniteCompletion F p) S (b x) := by
    intro x
    change e (a (algebraMap _ _ x)) = _
    rw [a.commutes, hb]
  obtain ⟨π, hπ⟩ := compare_actions t.val q hq b.toRingEquiv j hj
  refine ⟨t, hwt, ht, b, ι, L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, q, hwq, hq, hdeg'.trans hdeg,
    fun x => (hmem' x).trans (hmem _), j, π, hj, ?_, hπ⟩
  intro x
  exact (he (a (algebraMap L _ x))).trans (ha x)

end Langlands.Stabilization.Local.ExactCompletion

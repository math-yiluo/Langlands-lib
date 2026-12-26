import Langlands.Stabilization.Ordinary.Local.FullPlaceApproximation

/-! # Density of rational norms in the local norm image -/

open CategoryTheory Langlands.Tate Langlands.Global
open Langlands.ClassFieldTheory.Local Langlands.ClassFieldTheory.Global
open scoped MonoidalCategory NumberField

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v

private theorem dense_units {E : Type u} [Field E] [NumberField E] (w : FinitePlace E) :
    DenseRange (Units.map (algebraMap E (w.adicCompletion E)).toMonoidHom) := by
  apply dense_iff_inter_open.mpr
  intro U ho hn
  obtain ⟨x, u, hu, he⟩ := (w.denseRange_algebraMap E).exists_mem_open
    (IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap U ho) (hn.image Units.val)
  have hx : x ≠ 0 := by
    intro h
    exact u.ne_zero (he.trans (by rw [h, map_zero]))
  exact ⟨u, hu, Units.mk0 x hx, Units.ext he.symm⟩

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
  {M D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  {T : Type v} [AddCommGroup T] (P : FullPlace M) (t : (M ⊗ D).ρ.invariants ≃+ T)

private theorem read_principal_norm (x : Eˣ) (d : D) :
    P.readAt t (principal D (normToInvariants (unitsRepresentation F E ⊗ D)
      (TensorProduct.tmul IntegralScalar.{u} (M := (unitsRepresentation F E).V) (N := D.V)
        (Additive.ofMul x) d))) =
    P.localNorm t d (Units.map (algebraMap E (P.w.1.adicCompletion E)).toMonoidHom x) := by
  let j := ((principalIdeleCoefficients F E) ⊗ₘ 𝟙 D) ≫ (P.projection ⊗ₘ 𝟙 D)
  let a := TensorProduct.tmul IntegralScalar.{u} (M := (unitsRepresentation F E).V)
    (N := D.V) (Additive.ofMul x) d
  have h : j.hom a = TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V)
      (P.q.inv.hom (Additive.ofMul (Units.map (algebraMap E (P.w.1.adicCompletion E)).toMonoidHom x))) d := by
    change (P.projection ⊗ₘ 𝟙 D).hom (((principalIdeleCoefficients F E) ⊗ₘ 𝟙 D).hom a) = _
    rw [show ((principalIdeleCoefficients F E) ⊗ₘ 𝟙 D).hom a = _ from
      Representation.IntertwiningMap.tensor_apply (principalIdeleCoefficients F E).hom
        (Rep.Hom.hom (𝟙 D)) (Additive.ofMul x) d]
    exact Representation.IntertwiningMap.tensor_apply P.projection.hom (Rep.Hom.hom (𝟙 D)) _ _
  unfold localNorm
  apply congrArg t
  apply Subtype.ext
  rw [← h]
  exact congrArg (fun k : (unitsRepresentation F E ⊗ D) ⟶ (M ⊗ D) => k.hom a) (Rep.norm_comm j).symm

end FullPlace

theorem fullPlaceApproximation : FullPlaceApproximationStatement.{u,v} := by
  intro F E _ _ _ _ _ _ _ M D P T _ _ _ t hc y
  let H := ((P.readAt t).comp ((principal D).comp
    (normToInvariants (unitsRepresentation F E ⊗ D)).toAddMonoidHom)).range
  have hlocal (d : D) (x : (P.w.1.adicCompletion E)ˣ) : P.localNorm t d x ∈ H.topologicalClosure := by
    refine (dense_units P.w.1).induction_on (p := fun z => P.localNorm t d z ∈ H.topologicalClosure)
      x (H.isClosed_topologicalClosure.preimage (hc d)) ?_
    intro a
    apply H.le_topologicalClosure
    exact ⟨_, P.read_principal_norm t a d⟩
  refine TensorProduct.inductionOn (R := IntegralScalar.{u}) (M := M.V) (N := D.V)
    (motive := fun z => t (normToInvariants (M ⊗ D) z) ∈ H.topologicalClosure) y ?_ ?_
  · intro a d
    have h : P.q.inv.hom (P.q.hom.hom a) = a :=
      congrArg (fun f : Rep.res P.dec M ⟶ Rep.res P.dec M => f.hom a) P.q.hom_inv_id
    rw [← h]
    exact hlocal d (@Additive.toMul (P.w.1.adicCompletion E)ˣ (P.q.hom.hom a))
  · intro a b ha hb
    rw [map_add, map_add]
    exact H.topologicalClosure.add_mem ha hb

end Langlands.Stabilization.Ordinary.Local

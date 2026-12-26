import Langlands.Stabilization.Ordinary.Local.RegularNormTensor
import Langlands.Stabilization.Ordinary.Local.RegularNormCharactersProof

/-! # Evaluation on pure tensor norms and the regular norm image -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Local Filter Topology
open scoped MonoidalCategory

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u v z

variable {K E : Type u} [Field K] [Field E] [Algebra K E]
  {G : Type u} [Group G] {m : (E ≃ₐ[K] E) →* G}
  {M D : Rep.{u} IntegralScalar.{u} G} {T : Type v} [AddCommGroup T]
  (q : Rep.res m M ≅ unitsRepresentation K E) (t : (M ⊗ D).ρ.invariants ≃+ T)

private theorem eval_conjugate (σ : E ≃ₐ[K] E) (x : Eˣ) :
    q.hom.hom (M.ρ (m σ) (q.inv.hom (Additive.ofMul x))) =
      Additive.ofMul (Units.map σ.toRingEquiv.toMonoidHom x) := by
  have hi : q.hom.hom (q.inv.hom (Additive.ofMul x)) = Additive.ofMul x :=
    congrArg (fun f : unitsRepresentation K E ⟶ unitsRepresentation K E =>
      f.hom (Additive.ofMul x)) q.inv_hom_id
  have h := Rep.hom_comm_apply q.hom σ (q.inv.hom (Additive.ofMul x))
  rw [hi, unitsRepresentation_ρ_apply] at h
  exact h

private theorem pair_tmul (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (a : M) (d : D) :
    pairTensor q φ (TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V) a d) =
      (φ d).down • (q.hom.hom a : Additive Eˣ) := by
  rw [pairTensor, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul]
  rfl

private theorem eval_norm [Fintype (E ≃ₐ[K] E)] [Fintype G] (hm : Function.Bijective m)
    (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u}) (d : D) (x : Eˣ) :
    tensorCharacter q t φ (normPoint q t d x) =
      Additive.ofMul (monomial (fun σ => (φ (D.ρ (m σ) d)).down) x) := by
  let a := TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V)
    (q.inv.hom (Additive.ofMul x)) d
  change pairTensor q φ (t.symm (t (normToInvariants (M ⊗ D) a))).val = _
  rw [AddEquiv.symm_apply_apply]
  change pairTensor q φ ((M ⊗ D).ρ.norm a) = _
  rw [Representation.norm, LinearMap.sum_apply, map_sum, monomial, ofMul_prod]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective m hm) _ _ (fun σ => ?_)
  dsimp only [a]
  rw [Rep.tensor_ρ, Representation.tprod_apply, TensorProduct.map_tmul, pair_tmul]
  exact (ofMul_zpow _ _).trans (congrArg (fun z : Additive Eˣ => (φ (D.ρ (m σ) d)).down • z)
    (eval_conjugate q σ x).symm)

private theorem normPoint_one [Fintype G] (d : D) : normPoint q t d 1 = 0 := by
  unfold normPoint
  change t (normToInvariants (M ⊗ D) (TensorProduct.tmul IntegralScalar.{u}
    (M := M.V) (N := D.V) (q.inv.hom 0) d)) = 0
  rw [map_zero, TensorProduct.zero_tmul, map_zero, map_zero]

private theorem exponent_ne_zero (φ : D.V →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (hφ : φ ≠ 0) (m : (E ≃ₐ[K] E) →* G) :
    ∃ d : D, (fun σ => (φ (D.ρ (m σ) d)).down) ≠ 0 := by
  by_contra! h
  apply hφ
  ext d
  have e := congrFun (h d) 1
  simpa using e

/-- Characters evaluate on norms of pure tensors as monomials, and the
regular set is open, dense, symmetric and meets the norm image. -/
theorem regularNormTensor : RegularNormTensorStatement.{u,v,z} := by
  intro K E _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ m hm M D q T _ t
  refine ⟨eval_norm q t hm, ?_⟩
  intro _ _ ι _ φ hφ hc hn U
  let χ := fun i => tensorCharacter q t (φ i)
  have test := (regularNormCharacters.{u,u,v,z} K E).2
  obtain ⟨ho, hd, hi⟩ := test T ι χ hc (by
    intro i
    obtain ⟨d, he⟩ := exponent_ne_zero (φ i) (hφ i) m
    exact ⟨normPoint q t d, _, hn d, normPoint_one q t d, he, eval_norm q t hm (φ i) d⟩)
  refine ⟨ho, hd, hi, ?_⟩
  let L := t.toAddMonoidHom.comp (normToInvariants (M ⊗ D)).toAddMonoidHom
  let H := L.range
  have hmem (d : D) (x : Eˣ) : normPoint q t d x ∈ H :=
    ⟨TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V)
      (q.inv.hom (Additive.ofMul x)) d, rfl⟩
  have hr := test H ι (fun i => (χ i).comp H.subtype)
    (fun i => (hc i).comp continuous_subtype_val) (by
      intro i
      obtain ⟨d, he⟩ := exponent_ne_zero (φ i) (hφ i) m
      refine ⟨fun x => ⟨normPoint q t d x, hmem d x⟩, _, ?_, Subtype.ext (normPoint_one q t d),
        he, eval_norm q t hm (φ i) d⟩
      rw [ContinuousAt, tendsto_subtype_rng]
      exact hn d)
  obtain ⟨⟨a, y, rfl⟩, hy⟩ := hr.2.1.nonempty
  exact ⟨y, hy⟩

end Langlands.Stabilization.Ordinary.Local

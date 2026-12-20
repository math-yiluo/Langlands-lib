import Langlands.Endoscopy.Weighted.RestrictedChart
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Ngo.Nonstandard.TorusMultipleProof

/-! # Identifying the field tori by their common action on the character lattice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {D H : BasedDatum} {Γ : Type*} [Group Γ]
    {ρ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I} {P : Set H.I}
    {F : Type*} [Field F] {π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ}
    {X : ToralPoint D (SeparableClosure F)}
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- Conjugation by the lattice identification takes a Levi twist of the
restricted pinned action to a Levi twist of the original action. -/
theorem ParameterRestriction.chart (R : ParameterRestriction ρ η S P)
    {d : H.X ≃ₗ[ℤ] geometricCharacters U}
    (hd : ToralChart P η π (X.comp R.e.toLinearMap) d) :
    ToralChart S ρ π X (R.e.symm.trans d) := by
  intro σ
  obtain ⟨⟨v, hv, he⟩, h⟩ := hd σ
  have hc (χ : H.X) : latticeAction (R.e.symm.trans d) σ (R.e χ) = R.e (latticeAction d σ χ) := by
    change R.e (latticeAction d σ (R.e.symm (R.e χ))) = _
    rw [R.e.symm_apply_apply]
  constructor
  · obtain ⟨u, hu, ha⟩ := R.action (π σ)
    obtain ⟨w, hw, hwv⟩ := R.backward (v * u) (mul_mem hv hu)
    refine ⟨w, hw, LinearMap.ext fun x => ?_⟩
    obtain ⟨χ, rfl⟩ := R.e.surjective x
    rw [hc, he]
    apply w.symm.injective
    change w.symm (R.e (v ((η (π σ)).weightEquiv χ))) =
      w.symm (w ((ρ (π σ)).weightEquiv (R.e χ)))
    rw [hwv, w.symm_apply_apply]
    change R.e (u.symm (v.symm (v ((η (π σ)).weightEquiv χ)))) = _
    rw [v.symm_apply_apply]
    apply (ρ (π σ)).weightEquiv.symm.injective
    rw [ha, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · intro x
    obtain ⟨χ, rfl⟩ := R.e.surjective x
    rw [hc]
    exact h χ

/-- Two charts for the same regular point give the same integral action. -/
theorem ToralChart.action_eq (hX : ToralRegular X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} {d : D.X ≃ₗ[ℤ] geometricCharacters U}
    (he : ToralChart S ρ π X e) (hd : ToralChart S ρ π X d) (σ : Ω ≃ₐ[F] Ω) :
    latticeAction e σ = latticeAction d σ := by
  obtain ⟨⟨a, ha, h₁⟩, h⟩ := he σ
  obtain ⟨⟨b, hb, h₂⟩, k⟩ := hd σ
  have eq : a = b := by
    apply mul_inv_eq_one.mp
    apply toralRegular_free X hX hW _ (mul_mem ha (inv_mem hb))
    intro x
    obtain ⟨y, rfl⟩ := (b * (ρ (π σ)).weightEquiv).surjective x
    rw [← LinearEquiv.mul_apply, ← mul_assoc, mul_assoc a b⁻¹ b, inv_mul_cancel, mul_one]
    rw [h₁] at h
    rw [h₂] at k
    exact (h y).trans (k y).symm
  rw [h₁, h₂, eq]

set_option maxHeartbeats 800000 in
private theorem chart_hom (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (e : D.X ≃ₗ[ℤ] geometricCharacters T) (d : D.X ≃ₗ[ℤ] geometricCharacters U)
    (h : ∀ σ, latticeAction e σ = latticeAction d σ) :
    ∃ f : T ⟶ U, ∀ χ, (BC).map f ≫ d χ = e χ := by
  let L := (d.symm.trans e).toLinearMap
  have hL (σ : Ω ≃ₐ[F] Ω) (x : geometricCharacters U) :
      L (characterLattice.galoisRepresentation F Ω U σ x) =
        characterLattice.galoisRepresentation F Ω T σ (L x) := by
    obtain ⟨χ, rfl⟩ := d.surjective x
    change e (latticeAction d σ χ) = characterLattice.galoisRepresentation F Ω T σ (e (d.symm (d χ)))
    rw [← h σ, d.symm_apply_apply]
    exact e.apply_symm_apply _
  let A : MultiplicativeTypeGroup F := ⟨T, hT.isMultiplicativeType⟩
  let B : MultiplicativeTypeGroup F := ⟨U, hU.isMultiplicativeType⟩
  let Y := MultiplicativeTypeGroup.characterFunctor F
  let a : Y.obj (op B) ⟶ Y.obj (op A) :=
    FGDiscreteGaloisModule.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ L hL)
  refine ⟨(Y.preimage a).unop.hom, fun χ => ?_⟩
  have hm : (BC).map (Y.preimage a).unop.hom ≫ d χ = L (d χ) :=
    congrArg (fun b => FGDiscreteGaloisModule.hom b (d χ)) (Y.map_preimage a)
  exact hm.trans (congrArg e (d.symm_apply_apply χ))

/-- The unique isomorphism realizing the change of charts on characters. -/
theorem ToralChart.existsUnique_iso (hX : ToralRegular X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} {d : D.X ≃ₗ[ℤ] geometricCharacters U}
    (he : ToralChart S ρ π X e) (hd : ToralChart S ρ π X d) :
    ∃! f : T ≅ U, ∀ χ, (BC).map f.hom ≫ d χ = e χ := by
  obtain ⟨f, hf⟩ := chart_hom (D := D) hT hU e d (he.action_eq hX hW hd)
  obtain ⟨g, hg⟩ := chart_hom (D := D) hU hT d e (hd.action_eq hX hW he)
  refine ⟨⟨f, g, ?_, ?_⟩, hf, fun i hi => ?_⟩
  · apply torusHom_ext hT hT
    intro x
    obtain ⟨χ, rfl⟩ := e.surjective x
    rw [Functor.map_comp, Category.assoc, hg, hf, (BC).map_id, Category.id_comp]
  · apply torusHom_ext hU hU
    intro x
    obtain ⟨χ, rfl⟩ := d.surjective x
    rw [Functor.map_comp, Category.assoc, hf, hg, (BC).map_id, Category.id_comp]
  · apply Iso.ext
    apply torusHom_ext hT hU
    intro x
    obtain ⟨χ, rfl⟩ := d.surjective x
    exact (hi χ).trans (hf χ).symm

theorem restrictedChart {D H : BasedDatum} {Γ : Type*} [Group Γ]
    {ρ : Γ →* D.datum.Aut} {η : Γ →* H.datum.Aut} {S : Set D.I} {P : Set H.I}
    (R : ParameterRestriction ρ η S P) {F : Type*} [Field F]
    (π : (SeparableClosure F ≃ₐ[F] SeparableClosure F) →* Γ)
    (X : ToralPoint D (SeparableClosure F)) :
    RestrictedChartStatement R π X :=
  ⟨fun _ _ hd => R.chart hd, fun hX hW _ _ hT hU _ _ he hd => he.existsUnique_iso hX hW hT hU hd⟩

end Langlands.Endoscopy.Weighted

import Langlands.GroupScheme.Rational.InnerFormCenterDescent
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelIndex
import Langlands.GroupScheme.Rational.TrialitarianNormOneCenter

/-! # Triality of the quasi-split inner model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.QuasiSplitInnerForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (q : QuasiSplitInnerForm G) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom q.model.X.hom] [LocallyOfFiniteType q.model.X.hom]

/-- The quasi-split inner model has the same D4 Cartan matrix and still has
no leaf fixed by the full star action. -/
theorem exists_trialitarianIndex_model (hG : IsSimplyConnected G)
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 4)
    (hD : ∀ a b, d.cartan a b = CartanMatrix.D 4 (e a) (e b))
    (hno : ∀ a : d.Vertex, e a ≠ 1 →
      ∃ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, d.star σ a ≠ a) :
    ∃ (d₀ : TitsIndexData q.model) (e₀ : d₀.Vertex ≃ Fin 4),
      (∀ a b, d₀.cartan a b = CartanMatrix.D 4 (e₀ a) (e₀ b)) ∧
      ∀ a : d₀.Vertex, e₀ a ≠ 1 →
        ∃ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, d₀.star σ a ≠ a := by
  classical
  have hM := q.isSimplyConnected_model hG
  obtain ⟨d₀⟩ := titsIndexExistence F q.model hM.isSemisimple
  obtain ⟨s, hs⟩ := q.exists_vertexEquiv_cartan d d₀
  let e₀ := s.trans e
  have hD₀ (a b : d₀.Vertex) : d₀.cartan a b = CartanMatrix.D 4 (e₀ a) (e₀ b) :=
    (hs a b).symm.trans (hD (s a) (s b))
  refine ⟨d₀, e₀, hD₀, ?_⟩
  let z := CommGroupScheme.groupHom d.toralCenter.torusMap ≫ d.pinning.inclusion
  obtain ⟨c⟩ := q.nonempty_kernelIsoCenter z d.toralCenter.isCenter
  let u := d₀.isoToralCenter q.isAdjointQuotient.kernelCenter
  let v := CommGroupScheme.isoOfGroupIso (c.symm ≪≫ u)
  let Ω := SeparableClosure F
  let b := algebraBaseMap F Ω
  let V := (CommGroupScheme.baseChange b).mapIso v
  let φ := characterLattice.precompose V.hom
  have hφ : Function.Injective φ := fun x y h => (cancel_epi V.hom).mp h
  intro a ha
  by_contra! hf
  let χ := d₀.centerFundamentalCharacter hM a
  have hχ (σ : Ω ≃ₐ[F] Ω) :
      characterLattice.galoisRepresentation F Ω d₀.toralCenter.group σ χ = χ := by
    change _ = d₀.centerFundamentalCharacter hM a
    rw [show χ = d₀.centerFundamentalCharacter hM a from rfl, d₀.centerFundamentalCharacter_galois, hf]
  have hfixed (σ : Ω ≃ₐ[F] Ω) :
      characterLattice.galoisRepresentation F Ω d.toralCenter.group σ (φ χ) = φ χ := by
    change _ = V.hom ≫ χ
    rw [show φ χ = V.hom ≫ χ from rfl]
    exact (characterLattice.galoisRepresentation_precompose F Ω v.hom σ χ).trans
      (congrArg (fun t => V.hom ≫ t) (hχ σ))
  have hzero := d.eq_zero_of_centerCharacter_fixed_D4_no_fixed_leaf e hD hG hno (φ χ) hfixed
  exact d₀.centerFundamentalCharacter_D4_leaf_ne_zero e₀ hD₀ hM a ha
    (hφ (hzero.trans (map_zero φ).symm))

end Langlands.GroupScheme.QuasiSplitInnerForm

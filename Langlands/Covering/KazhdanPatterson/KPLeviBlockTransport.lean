import Langlands.Covering.KazhdanPatterson.KPLeviBlockQuotient
import Langlands.Analysis.HilbertSumTransport

/-! # Pullback of discrete summands on a block quotient -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson
open MeasureTheory Global Analysis

section Measure
variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} (q : U ≃ᵐ V) (hq : MeasurePreserving q μ ν)

private theorem compMeasurePreserving_eq {f g : U → V} (hf : MeasurePreserving f μ ν)
    (hg : MeasurePreserving g μ ν) (h : f = g) (x : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving f hf x = Lp.compMeasurePreserving g hg x := by subst g; rfl

/-- Pullback of complex square-integrable classes by a measure-preserving equivalence. -/
def quotientL2Pullback (hq : MeasurePreserving q μ ν) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let hq' := hq.symm q
  refine LinearIsometryEquiv.ofLinearIsometry (Lp.compMeasurePreservingₗᵢ ℂ q hq)
    (Lp.compMeasurePreservingₗ ℂ q.symm hq') (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
  · change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (compMeasurePreserving_eq _ (MeasurePreserving.id _) q.symm_comp_self x).trans
      (Lp.compMeasurePreserving_id_apply x)
  · change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ x) = x
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact (compMeasurePreserving_eq _ (MeasurePreserving.id _) q.self_comp_symm x).trans
      (Lp.compMeasurePreserving_id_apply x)

theorem quotientL2Pullback_intertwines {f : U → U} {g : V → V}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g ν ν)
    (he : ∀ x, q (f x) = g (q x)) (x : Lp ℂ 2 ν) :
    quotientL2Pullback q hq (Lp.compMeasurePreserving g hg x) =
      Lp.compMeasurePreserving f hf (quotientL2Pullback q hq x) := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ x) =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ x)
  rw [← Lp.compMeasurePreserving_comp_apply,← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_eq _ _ (funext fun a => (he a).symm) x

/-- Invariance of a measure pulled back by an equivariant measurable equivalence. -/
theorem measurePreserving_pullback {f : U → U} {g : V → V}
    (hg : MeasurePreserving g ν ν) (he : ∀ x, q (f x) = g (q x)) :
    MeasurePreserving f (ν.map q.symm) (ν.map q.symm) := by
  have eq : f = q.symm ∘ g ∘ q := funext fun x => by
    simp only [Function.comp_apply,← he,q.symm_apply_apply]
  rw [eq]
  exact (q.symm.measurable.measurePreserving ν).comp
    (hg.comp (MeasurePreserving.symm q.symm (q.symm.measurable.measurePreserving ν)))

end Measure

section Action
variable {G H : Type*} [Group G] [Group H]
  {Γ : Subgroup G} {Δ : Subgroup H}
  [MeasurableSpace (LeftCosetSpace Γ)] [MeasurableSpace (LeftCosetSpace Δ)]

/-- The right regular representation of a covered block on its quotient. -/
def blockQuotientL2Action (ν : Measure (LeftCosetSpace Δ))
    (hν : ∀ h, MeasurePreserving (LeftCosetSpace.rightTranslate Δ h) ν ν) :
    Representation ℂ H (Lp ℂ 2 ν) where
  toFun h := Lp.compMeasurePreservingₗ ℂ _ (hν h)
  map_one' := by
    apply LinearMap.ext
    intro x
    exact (compMeasurePreserving_eq (hν 1) (MeasurePreserving.id _)
      (funext (LeftCosetSpace.rightTranslate_one Δ)) x).trans (Lp.compMeasurePreserving_id_apply x)
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    exact (compMeasurePreserving_eq (hν (g * h)) ((hν h).comp (hν g))
      (funext fun a => (LeftCosetSpace.rightTranslate_mul Δ g h a).symm) x).trans
      (Lp.compMeasurePreserving_comp_apply x (hν h) (hν g))

variable (e : G ≃* H) (q : LeftCosetSpace Γ ≃ᵐ LeftCosetSpace Δ)
  (he : ∀ g x, q (LeftCosetSpace.rightTranslate Γ g x) = LeftCosetSpace.rightTranslate Δ (e g) (q x))
  {μ : Measure (LeftCosetSpace Γ)} {ν : Measure (LeftCosetSpace Δ)}
  (hμ : ∀ g, MeasurePreserving (LeftCosetSpace.rightTranslate Γ g) μ μ)
  (hν : ∀ h, MeasurePreserving (LeftCosetSpace.rightTranslate Δ h) ν ν)
  (hq : MeasurePreserving q μ ν)

include he in
theorem blockQuotientL2Action_intertwines (g : G) (x : Lp ℂ 2 ν) :
    quotientL2Pullback q hq (blockQuotientL2Action ν hν (e g) x) =
      blockQuotientL2Action μ hμ g (quotientL2Pullback q hq x) :=
  quotientL2Pullback_intertwines q hq (hμ g) (hν (e g)) (he g) x

include he in
theorem blockQuotientL2Action_irreducible {W : Submodule ℂ (Lp ℂ 2 ν)}
    (hW : IsIrreducibleSubrepresentation (blockQuotientL2Action ν hν) W) :
    IsIrreducibleSubrepresentation (blockQuotientL2Action μ hμ)
      (W.map (quotientL2Pullback q hq).toLinearEquiv.toLinearMap) := by
  let ρ : Representation ℂ G (Lp ℂ 2 ν) := (blockQuotientL2Action ν hν).comp e.toMonoidHom
  have hp : IsIrreducibleSubrepresentation ρ W := by
    obtain ⟨hcl,hne,hinv,hirr⟩ := hW
    refine ⟨hcl,hne,fun g => hinv (e g),fun Y hY hc hi => hirr Y hY hc ?_⟩
    intro h
    obtain ⟨g,rfl⟩ := e.surjective h
    exact hi g
  exact hp.map_linearIsometryEquiv (quotientL2Pullback q hq)
    (blockQuotientL2Action_intertwines e q he hμ hν hq)

end Action
end Langlands.KazhdanPatterson

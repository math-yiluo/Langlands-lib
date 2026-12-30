import Langlands.Ngo.Endoscopy.Pinned
import Langlands.GroupScheme.Reductive.PinnedGaloisStarAction
import Langlands.GroupScheme.Reductive.StarActionFiniteStageLift
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.Endoscopy.Weighted.DiagramPinnedForm

/-! # Finite Galois descent for the based datum of a diagram -/

noncomputable section

open AlgebraicGeometry
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence Langlands.GroupScheme.StarActionFiniteStage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Weighted

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A quasi-split group and its torus over the base field, with the prescribed
based action realized by both Galois actions on the splitting field. -/
structure DiagramFiniteForm (D : BasedDatum.{0,0,0})
    (ψ : Gal(K/F) →* basedAutomorphisms D.datum D.base) where
  model : DiagramPinned F K
  quasiSplit : IsQuasiSplit model.group
  equiv : RootPairing.Equiv D.datum model.datum.datum
  simple : ∀ i, i ∈ D.simple ↔ equiv.indexEquiv i ∈ model.datum.simple
  ordinary : ∀ σ, equiv.comp (ψ σ).val = (model.pin.galoisAction σ).comp equiv
  star : ∀ σ, equiv.comp (ψ σ).val = (LocalDuality.pinningStar model.pin σ).val.comp equiv

namespace DiagramFiniteForm

/-- Transport the given action to the pinned Chevalley model and descend
its group and maximal torus simultaneously. -/
def ofAction [FiniteDimensional F K] [IsGalois F K] (D : BasedDatum.{0,0,0})
    (ψ : Gal(K/F) →* basedAutomorphisms D.datum D.base) : DiagramFiniteForm D ψ := by
  let p := splitPinning D K
  let : IsAffineHom (splitGroup D K).X.hom := p.isConnectedReductive.isAffineHom
  let q : Gal(K/F) →* p.basedRootDatumAut := (splitOuterEquiv D K).toMonoidHom.comp ψ
  let s := p.galoisTorusSolution q
  let H := s.group.obj
  have hH : IsQuasiSplit H := p.isQuasiSplit_galoisQuasiSplitSolution q
  have : IsAffineHom H.X.hom := s.reductive.isAffineHom
  have : Smooth H.X.hom := s.reductive.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  let e := (splitDatumEquiv D K).symm
  have he (σ) : e.comp (ψ σ).val = (q σ).val.comp e := comp_eq_conjAut_comp e (ψ σ).val
  refine ⟨{ group := H, pin := s.pinningData }, hH, s.rootEquiv.comp e, ?_, ?_, ?_⟩
  · intro i
    exact ((basedChevGroup K D.datum D.base).splitPinning_simple_iff i).symm.trans
      (s.rootEquiv_preserves_base _)
  · intro σ
    have h : s.rootEquiv.comp (q σ).val = (s.pinningData.galoisAction σ).comp s.rootEquiv := by
      rw [s.galoisAction_eq_conjAut]
      exact comp_eq_conjAut_comp s.rootEquiv (q σ).val
    rw [RootPairing.Equiv.comp_assoc, he, ← RootPairing.Equiv.comp_assoc s.rootEquiv, h,
      RootPairing.Equiv.comp_assoc]
  · intro σ
    rw [RootPairing.Equiv.comp_assoc, he, ← RootPairing.Equiv.comp_assoc s.rootEquiv,
      s.starAction_intertwine, RootPairing.Equiv.comp_assoc]
    rfl

/-- Keep the descended group and extend its pinning to the separable closure.
The action on the based datum is inflated by restriction. -/
theorem lift {D : BasedDatum.{0,0,0}} {L : IntermediateField F (SeparableClosure F)}
    [FiniteDimensional F L] [IsGalois F L]
    {ψ : Gal(L/F) →* basedAutomorphisms D.datum D.base} (A : DiagramFiniteForm D ψ) :
    ∃ (d : GaloisPinningData F (SeparableClosure F) A.model.group)
      (e : RootPairing.Equiv D.datum (LocalDuality.pinningDatum d).datum),
      (∀ i, i ∈ D.simple ↔ e.indexEquiv i ∈ (LocalDuality.pinningDatum d).simple) ∧
      ∀ τ : Gal(SeparableClosure F/F), e.comp (ψ (τ.restrictNormal L)).val =
        (LocalDuality.pinningStar d τ).val.comp e := by
  obtain ⟨d, f, hf, hfσ⟩ := exists_lift A.model.pin
    (algebraBaseMap_comp_algebraBaseMap F L (SeparableClosure F))
  refine ⟨d, f.comp A.equiv, fun i => (A.simple i).trans (hf _), ?_⟩
  intro τ
  have h := hfσ (τ.restrictNormal L) τ (fun x => (τ.restrictNormal_commutes L x).symm)
  rw [RootPairing.Equiv.comp_assoc, A.star, ← RootPairing.Equiv.comp_assoc f]
  exact (congrArg (fun z => RootPairing.Equiv.comp z A.equiv) h).trans
    (RootPairing.Equiv.comp_assoc _ _ _)

end DiagramFiniteForm
end Langlands.Endoscopy.Weighted

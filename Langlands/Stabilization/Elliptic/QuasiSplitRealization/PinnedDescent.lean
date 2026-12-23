import Langlands.Ngo.Endoscopy.Pinned
import Langlands.GroupScheme.Reductive.PinnedGaloisStarAction
import Langlands.GroupScheme.Reductive.StarActionFiniteStageLift
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.Stabilization.Elliptic.DualModel.Embeddings

/-! # Realizing a based root datum with finite Galois action -/

noncomputable section

open AlgebraicGeometry
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence Langlands.GroupScheme.StarActionFiniteStage
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

/-- The action on the pinned datum of the split Chevalley group used as the
input to finite Galois descent. -/
def descentAction (D : BasedDatum.{0,0,0}) (K : Type) [Field K] {A : Type} [Group A]
    (ψ : A →* basedAutomorphisms D.datum D.base) : A →* (splitPinning D K).basedRootDatumAut :=
  (splitOuterEquiv D K).toMonoidHom.comp ψ

variable {F : Type} [Field F] [NumberField F]

/-- Realize a based datum with action through a finite Galois subextension of the
algebraic closure. The comparison uses the same maximal torus choice and star
convention as the construction of dual torus embeddings. -/
theorem exists_quasiSplit (D : BasedDatum.{0,0,0})
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (ψ : Gal(K/F) →* basedAutomorphisms D.datum D.base) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (hH : IsQuasiSplit H) (a : Choice F H)
      (e : RootPairing.Equiv D.datum (baseDatum hH.isConnectedReductive a).datum),
      (∀ i, i ∈ D.base.support ↔ e.indexEquiv i ∈ (baseDatum hH.isConnectedReductive a).base.support) ∧
      ∀ τ : Gal(AlgebraicClosure F/F),
        RootPairing.Equiv.comp e (ψ (τ.restrictNormal K)).val =
          RootPairing.Equiv.comp (star hH.isConnectedReductive a τ).val e := by
  let p := splitPinning D K
  let : IsAffineHom (splitGroup D K).X.hom := p.isConnectedReductive.isAffineHom
  let q : Gal(K/F) →* p.basedRootDatumAut := descentAction D K ψ
  let s := p.galoisTorusSolution q
  let H := s.group.obj
  have hH : IsQuasiSplit H := p.isQuasiSplit_galoisQuasiSplitSolution q
  have : IsAffineHom H.X.hom := s.reductive.isAffineHom
  have : Smooth H.X.hom := s.reductive.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  let a := chosenChoice F H hH.isConnectedReductive
  obtain ⟨d, f, hf, hfσ⟩ := exists_lift s.pinningData
    (algebraBaseMap_comp_algebraBaseMap F K (AlgebraicClosure F))
  obtain ⟨-, -, g, -, -, hg, hgσ⟩ := starActionIndependence F (AlgebraicClosure F) H d
    (pin hH.isConnectedReductive a)
  let e := (splitDatumEquiv D K).symm
  refine ⟨H, inferInstance, inferInstance, hH, a, g.comp (f.comp (s.rootEquiv.comp e)), ?_, ?_⟩
  · intro i
    exact ((basedChevGroup K D.datum D.base).splitPinning_simple_iff i).symm.trans
      ((s.rootEquiv_preserves_base _).trans ((hf _).trans (hg _)))
  · intro τ
    let σ := τ.restrictNormal K
    have he : e.comp (ψ σ).val = (q σ).val.comp e := comp_eq_conjAut_comp e (ψ σ).val
    have hf' := hfσ σ τ (fun x => (τ.restrictNormal_commutes K x).symm)
    rw [RootPairing.Equiv.comp_assoc, RootPairing.Equiv.comp_assoc,
      RootPairing.Equiv.comp_assoc, he, ← RootPairing.Equiv.comp_assoc s.rootEquiv,
      s.starAction_intertwine, RootPairing.Equiv.comp_assoc,
      ← RootPairing.Equiv.comp_assoc f, hf', RootPairing.Equiv.comp_assoc,
      ← RootPairing.Equiv.comp_assoc g, hgσ, RootPairing.Equiv.comp_assoc]
    rfl

end Langlands.Stabilization.Elliptic.QuasiSplitRealization

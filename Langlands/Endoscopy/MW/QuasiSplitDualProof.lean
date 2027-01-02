import Langlands.Endoscopy.MW.QuasiSplitDual
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedDual

/-! # Pinned descent for the quasi-split endoscopic group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.Endoscopy.Nonstandard Langlands.Ngo Langlands.Covering.Dual
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence Langlands.GroupScheme.StarActionFiniteStage
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.MW
open LocalDuality

/-- Dualize a based comparison and lift it to the pinned groups. -/
private theorem comparePinnedDual
    {F K : Type} [Field F] [Field K] [Algebra F K]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom]
    {A : GroupScheme (Spec (CommRingCat.of ℂ))} [IsAffineHom A.X.hom]
    (p : SplitPinning A) (ρ : Gal(K/F) → p.basedRootDatumAut)
    (d : GaloisPinningData F K H)
    (e : RootPairing.Equiv p.rootDatum.flip (pinningDatum d).datum)
    (he : ∀ i, i ∈ p.base.support ↔ e.indexEquiv i ∈ (pinningDatum d).base.support)
    (heσ : ∀ σ, e.comp (flipAut p.rootDatum (ρ σ).val) = (pinningStar d σ).val.comp e) :
    PinnedDualAction p ρ d := by
  let B := pinningDatum d
  let q := splitPinning (dualDatum B) ℂ
  let f := (splitDatumEquiv (dualDatum B) ℂ).symm
  let u : RootPairing.Equiv p.rootDatum q.rootDatum := f.comp (rootPairingEquivFlip e)
  have hu : ∀ i, i ∈ p.base.support ↔ u.indexEquiv i ∈ q.base.support := fun i =>
    (he i).trans ((basedChevGroup ℂ (dualDatum B).datum (dualDatum B).base).splitPinning_simple_iff
      (e.indexEquiv i)).symm
  refine ⟨p.isoOfRootDatumEquiv q u hu, fun σ => ?_⟩
  let b := pinningStar d σ
  let c := flipBased B.datum B.base b
  apply lift_intertwine p q u hu (ρ σ) (splitOuterEquiv (dualDatum B) ℂ c)
  have h₁ := flip_intertwine (P := p.rootDatum) e (ρ σ).val b.val (heσ σ)
  have h₂ := comp_eq_conjAut_comp f c.val
  unfold u
  rw [RootPairing.Equiv.comp_assoc, h₁, ← RootPairing.Equiv.comp_assoc]
  exact (congrArg (fun z => RootPairing.Equiv.comp z (rootPairingEquivFlip e)) h₂).trans
    (RootPairing.Equiv.comp_assoc _ _ _)

/-- Pinned descent followed by a change of geometric pinning. -/
theorem quasiSplitDual : QuasiSplitDualStatement := by
  intro F _ _ K _ _ A _ p ρ
  let D := dualDatum (complexDatum p)
  let ψ : Gal(K/F) →* basedAutomorphisms D.datum D.base :=
    (flipBased p.rootDatum p.base).toMonoidHom.comp ρ
  let p₀ := splitPinning D K
  let : IsAffineHom (splitGroup D K).X.hom := p₀.isConnectedReductive.isAffineHom
  let q : Gal(K/F) →* p₀.basedRootDatumAut := descentAction D K ψ
  let s := p₀.galoisTorusSolution q
  let H := s.group.obj
  have hH : IsQuasiSplit H := p₀.isQuasiSplit_galoisQuasiSplitSolution q
  have : IsAffineHom H.X.hom := s.reductive.isAffineHom
  have : Smooth H.X.hom := s.reductive.smooth
  have : LocallyOfFiniteType H.X.hom := inferInstance
  let e := (splitDatumEquiv D K).symm
  let u := s.rootEquiv.comp e
  have hu : ∀ i, i ∈ D.base.support ↔ u.indexEquiv i ∈ s.pinningData.base.support := fun i =>
    ((basedChevGroup K D.datum D.base).splitPinning_simple_iff i).symm.trans
      (s.rootEquiv_preserves_base _)
  have huσ (σ : Gal(K/F)) : u.comp (ψ σ).val = (s.pinningData.starAction σ).val.comp u := by
    have he : e.comp (ψ σ).val = (q σ).val.comp e := comp_eq_conjAut_comp e (ψ σ).val
    unfold u
    rw [RootPairing.Equiv.comp_assoc, he, ← RootPairing.Equiv.comp_assoc s.rootEquiv,
      s.starAction_intertwine, RootPairing.Equiv.comp_assoc]
  refine ⟨H, inferInstance, inferInstance, hH, ?_, ?_⟩
  · have hd : ∀ σ, s.pinningData.galoisAction σ ∈ s.pinningData.toSplitPinning.basedRootDatumAut := by
      intro σ
      rw [s.galoisAction_eq_conjAut]
      exact StarActionFiniteStage.conjAut_mem_basedRootDatumAut p₀ s.pinningData.toSplitPinning s.rootEquiv
        s.rootEquiv_preserves_base (q σ).property
    obtain ⟨v, hv⟩ := QuasiSplitPinnedRealization.exists_compatibleVectors s.pinningData hd
    let d := { s.pinningData with pinning := v }
    refine ⟨d, hd, hv, comparePinnedDual p ρ d u hu ?_⟩
    intro σ
    have h := huσ σ
    rw [s.pinningData.starAction_eq_galoisAction σ (hd σ)] at h
    change u.comp (ψ σ).val = (d.starAction σ).val.comp u
    rw [d.starAction_eq_galoisAction σ (hd σ)]
    exact h
  · intro d'
    obtain ⟨d, f, hf, hfσ⟩ := exists_lift s.pinningData
      (algebraBaseMap_comp_algebraBaseMap F K (AlgebraicClosure F))
    obtain ⟨-, -, g, -, -, hg, hgσ⟩ := starActionIndependence F (AlgebraicClosure F) H d d'
    apply comparePinnedDual p (fun τ => ρ (τ.restrictNormal K)) d' (g.comp (f.comp u))
    · intro i
      exact (hu i).trans ((hf _).trans (hg _))
    · intro τ
      let σ := τ.restrictNormal K
      have hf' := hfσ σ τ (fun x => (τ.restrictNormal_commutes K x).symm)
      change (g.comp (f.comp u)).comp (ψ σ).val = (d'.starAction τ).val.comp (g.comp (f.comp u))
      rw [RootPairing.Equiv.comp_assoc, RootPairing.Equiv.comp_assoc, huσ,
        ← RootPairing.Equiv.comp_assoc f, hf', RootPairing.Equiv.comp_assoc,
        ← RootPairing.Equiv.comp_assoc g, hgσ, RootPairing.Equiv.comp_assoc]

end Langlands.Endoscopy.MW

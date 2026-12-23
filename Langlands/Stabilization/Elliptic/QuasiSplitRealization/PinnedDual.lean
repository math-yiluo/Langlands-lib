import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PinnedDescent
import Langlands.Covering.Dual.RootPairingEquivFlip
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Comparison of the complex dual with a prescribed pinned group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Covering.Dual
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.StarActionIndependence
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

section Flip

variable {I J X Y Z W : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [AddCommGroup W] {P : RootDatum I X Y} {Q : RootDatum J Z W}

/-- Dualizing a comparison with the dual of `P` returns a comparison with `P`,
with the original left action on `P`. -/
theorem flip_intertwine (e : RootPairing.Equiv P.flip Q) (a : P.Aut) (b : Q.Aut)
    (h : e.comp (flipAut P a) = b.comp e) :
    (rootPairingEquivFlip e).comp a = (flipAut Q b).comp (rootPairingEquivFlip e) := by
  apply equiv_ext_of_weightMap
  intro x
  change e.coweightEquiv.symm (a.weightEquiv x) = b.coweightEquiv.symm (e.coweightEquiv.symm x)
  apply b.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply e.coweightEquiv.injective
  have h' (y : W) : a.weightEquiv.symm (e.coweightEquiv y) = e.coweightEquiv (b.coweightEquiv y) :=
    congrArg (fun z : RootPairing.Equiv P.flip Q => z.coweightMap y) h
  rw [← h', LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

end Flip

variable {G G' : GroupScheme (Spec (CommRingCat.of ℂ))}
    [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom]

/-- Functoriality of the pinned lift takes an equivariant comparison of based
root data to an equivariant isomorphism of the pinned groups. -/
theorem lift_intertwine (p : SplitPinning G) (q : SplitPinning G')
    (e : RootPairing.Equiv p.rootDatum q.rootDatum)
    (he : ∀ i, i ∈ p.base.support ↔ e.indexEquiv i ∈ q.base.support)
    (a : p.basedRootDatumAut) (b : q.basedRootDatumAut) (h : e.comp a.val = b.val.comp e) :
    (p.basedRootDatumAutLift a).asIso.hom ≫ (p.isoOfRootDatumEquiv q e he).groupIso.hom =
      (p.isoOfRootDatumEquiv q e he).groupIso.hom ≫ (q.basedRootDatumAutLift b).asIso.hom := by
  have heq : (p.isoOfBasedRootDatumAut a).trans (p.isoOfRootDatumEquiv q e he) =
      (p.isoOfRootDatumEquiv q e he).trans (q.isoOfBasedRootDatumAut b) := by
    unfold SplitPinning.isoOfBasedRootDatumAut
    rw [← SplitPinning.isoOfRootDatumEquiv_comp, ← SplitPinning.isoOfRootDatumEquiv_comp]
    congr 1
  exact congrArg (fun f : SplitPinning.Iso p q => f.groupIso.hom) heq

/-- The integral based datum of a pinned complex reductive group. -/
def complexDatum (p : SplitPinning G) : BasedDatum.{0,0,0} := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  exact {
    I := p.rootIndex
    X := characterLattice p.torus
    Y := cocharacterLattice p.torus
    cocharFree := Module.Free.of_equiv p.rootDatum.flip.toPerfPair.symm
    cocharFinite := p.isSplitTorus.finite_cocharacterLattice
    datum := p.rootDatum
    reduced := p.isReduced
    base := p.base }

/-- The pinned complex group with its given finite Galois action occurs as the
complex dual of a quasi-split group with its pinned action. -/
theorem exists_pinnedDual {F : Type} [Field F] [NumberField F] (p : SplitPinning G)
    (K : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F K] [IsGalois F K]
    (δ : Gal(K/F) →* p.basedRootDatumAut) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom H.X.hom)
      (_ : LocallyOfFiniteType H.X.hom) (hH : IsQuasiSplit H) (a : Choice F H)
      (E : G ≅ complexDual (baseDatum hH.isConnectedReductive a)),
      ∀ τ : Gal(AlgebraicClosure F/F),
        (p.basedRootDatumAutLift (δ (τ.restrictNormal K))).asIso.hom ≫ E.hom = E.hom ≫
          (dualPinnedAction (baseDatum hH.isConnectedReductive a)
            (star hH.isConnectedReductive a τ)).asIso.hom := by
  let D := dualDatum (complexDatum p)
  let ψ : Gal(K/F) →* basedAutomorphisms D.datum D.base :=
    (flipBased p.rootDatum p.base).toMonoidHom.comp δ
  obtain ⟨H, hA, hL, hH, a, e, he, heσ⟩ := exists_quasiSplit D K ψ
  let B := baseDatum hH.isConnectedReductive a
  let q := splitPinning (dualDatum B) ℂ
  let f := (splitDatumEquiv (dualDatum B) ℂ).symm
  let d : RootPairing.Equiv p.rootDatum q.rootDatum := f.comp (rootPairingEquivFlip e)
  have hd : ∀ i, i ∈ p.base.support ↔ d.indexEquiv i ∈ q.base.support := fun i =>
    (he i).trans ((basedChevGroup ℂ (dualDatum B).datum (dualDatum B).base).splitPinning_simple_iff
      (e.indexEquiv i)).symm
  refine ⟨H, hA, hL, hH, a, (p.isoOfRootDatumEquiv q d hd).groupIso, fun τ => ?_⟩
  let b := star hH.isConnectedReductive a τ
  let c := flipBased B.datum B.base b
  apply lift_intertwine p q d hd (δ (τ.restrictNormal K)) (splitOuterEquiv (dualDatum B) ℂ c)
  have h₁ := flip_intertwine (P := p.rootDatum) e (δ (τ.restrictNormal K)).val b.val (heσ τ)
  have h₂ := comp_eq_conjAut_comp f c.val
  unfold d
  rw [RootPairing.Equiv.comp_assoc, h₁, ← RootPairing.Equiv.comp_assoc]
  exact (congrArg (fun z => RootPairing.Equiv.comp z (rootPairingEquivFlip e)) h₂).trans
    (RootPairing.Equiv.comp_assoc _ _ _)

end Langlands.Stabilization.Elliptic.QuasiSplitRealization

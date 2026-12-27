import Langlands.Endoscopy.Weighted.DiagramReflectionLift
import Langlands.Endoscopy.Weighted.DiagramWeylMoveProof
import Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof
import Langlands.GroupScheme.Reductive.RootDatumWeylComparison

/-! # Ambient actions of reflections in a connected centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme RealTorusSpace Nonstandard

namespace DiagramReflectionLift

universe u

section Geometry

variable {K : Type u} [Field K] {H G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
  (q : SplitPinning H) (p : SplitPinning G)

private theorem action (e : p.rootDatum.Aut) (τ : p.torus ≅ p.torus)
    (he : ∀ χ, e.weightMap χ = τ.inv ≫ χ) (ν : cocharacterLattice p.torus) :
    e.coweightEquiv.symm ν = cocharacterLattice.congr τ ν := by
  apply e.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  apply p.rootDatum.flip.toPerfPair.injective
  ext χ
  change p.rootDatum.toLinearMap χ ν =
    p.rootDatum.toLinearMap χ (e.coweightEquiv (cocharacterLattice.congr τ ν))
  rw [← e.toLinearMap_weightEquiv, p.isRootDatum.1]
  have hχ : e.weightEquiv χ = characterLattice.congr τ χ := he χ
  rw [hχ, latticePairing_congr]

/-- An ambient Weyl element lifting a root reflection along a torus map
whose image has centralizer the ambient maximal torus. -/
theorem exists_weyl (i : H ⟶ G) (f : q.torus ⟶ p.torus)
    (hsq : q.inclusion ≫ i = CommGroupScheme.groupHom f ≫ p.inclusion)
    (hc : torusCentralizer (CommGroupScheme.groupHom f ≫ p.inclusion) =
      SubgroupFunctor.range p.inclusion) (j : q.rootIndex) :
    ∃ w ∈ p.rootDatum.weylGroup, ∀ y, w.coweightEquiv.symm (cocharacterMapInt f y) =
      cocharacterMapInt f (q.rootDatum.coreflection j y) := by
  obtain ⟨n, θ, hn, hθ⟩ := q.isRootDatum.2.2 j
  obtain ⟨σ, hσ, hcomm⟩ := DiagramWeylMoveProof.exists_isNormalizingPoint_ambient
    (U := q.torus) (T := p.torus) hsq p.isMaximalTorus.2.1.mono_overHom hc hn
  obtain ⟨w, hw, he⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint p hσ
  refine ⟨w, hw, fun y => ?_⟩
  have hθ' : ∀ χ, (RootPairing.Equiv.reflection q.rootDatum j).weightMap χ = θ.inv ≫ χ :=
    fun χ => DFunLike.congr_fun hθ.symm χ
  have hy := action q _ θ hθ' y
  rw [RootPairing.Equiv.reflection_coweightEquiv] at hy
  have hr : q.rootDatum.coreflection j y = cocharacterLattice.congr θ y :=
    (q.rootDatum.coreflection j).symm_apply_eq.mpr (q.rootDatum.coreflection_same j y).symm
      |>.symm.trans hy
  rw [action p w σ he, hr]
  change (y ≫ f) ≫ σ.hom = (y ≫ θ.hom) ≫ f
  have hs : θ.hom ≫ f = f ≫ σ.hom := congrArg Additive.ofMul hcomm
  rw [Category.assoc, Category.assoc, hs]

end Geometry

section Coordinates

variable {K : Type} [Field K] {U V : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom U.X.hom] [IsAffineHom V.X.hom]
  {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)

/-- Transport the normalizer actions to the coordinates of the diagram.
The two root datum identifications need only agree with the given map on
cocharacters. -/
def ofGeometry (q : SplitPinning U) (p : SplitPinning V) (i : U ⟶ V)
    (f : q.torus ⟶ p.torus)
    (hsq : q.inclusion ≫ i = CommGroupScheme.groupHom f ≫ p.inclusion)
    (hc : torusCentralizer (CommGroupScheme.groupHom f ≫ p.inclusion) =
      SubgroupFunctor.range p.inclusion)
    (eq : RootPairing.Equiv q.rootDatum G.datum)
    (ep : RootPairing.Equiv p.rootDatum D.datum)
    (hg : ∀ y, ep.coweightEquiv (C.g y) = cocharacterMapInt f (eq.coweightEquiv y)) :
    DiagramReflectionLift C := by
  choose w _ hw using exists_weyl q p i f hsq hc
  refine ⟨fun j => ep.comp ((w (eq.indexEquiv.symm j)).comp
    (RootPairing.Equiv.symm _ _ ep)), fun j y => ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  change C.g y = ep.coweightEquiv.symm ((w (eq.indexEquiv.symm j)).coweightEquiv
    (ep.coweightEquiv (C.g (G.datum.coreflection j y))))
  apply ep.coweightEquiv.injective
  rw [LinearEquiv.apply_symm_apply, hg, hg, eq.coweightEquiv_coreflection]
  exact (LinearEquiv.symm_apply_eq _).mp (hw _ _)

end Coordinates

end DiagramReflectionLift

end Langlands.Endoscopy.Weighted

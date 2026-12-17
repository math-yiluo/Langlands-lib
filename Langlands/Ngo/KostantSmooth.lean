import Langlands.Ngo.KostantTangent
import Langlands.GroupScheme.SplitKernelRetractGeometry
import Langlands.AlgebraicGeometry.SmoothEtaleSourceDescentProof
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Smoothness of the orbit of a Kostant section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.TangentSmoothness

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Test smoothness at the points over one algebraically closed extension. -/
theorem smooth_of_tangent_over_algClosed [IsAlgClosed K] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    [Smooth p] [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p)
    (h : ∀ x : Spec (CommRingCat.of K) ⟶ X,
      x ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k K)) →
      IsTangentSurjectiveAtExtension p q f x) : Smooth f := by
  let b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k K))
  let fK : pullback p b ⟶ pullback q b :=
    pullback.map p b q b f (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hf]) (by simp)
  have hfK₁ : fK ≫ pullback.fst q b = pullback.fst p b ≫ f := pullback.lift_fst _ _ _
  have hfK₂ : fK ≫ pullback.snd q b = pullback.snd p b :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have houter : IsPullback (pullback.fst p b) (fK ≫ pullback.snd q b) (f ≫ q) b := by
    rw [hfK₂, hf]
    exact IsPullback.of_hasPullback p b
  have hpb := (houter.of_bot hfK₁.symm (IsPullback.of_hasPullback q b)).flip
  have : Surjective b := surjective_specMap_algebraMap
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ?_
  have := locallyOfFinitePresentation_of_comp_eq fK hfK₂
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd p b)
  change Smooth fK
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    ← not_ne_iff, ← Set.nonempty_compl]
  intro H
  obtain ⟨z, hz, hzc⟩ :=
    nonempty_inter_closedPoints H fK.smoothLocus.2.isClosed_compl.isLocallyClosed
  let xK := pointOfClosedPoint (pullback.snd p b) z hzc
  have hxK : xK ≫ pullback.snd p b = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have hx : (xK ≫ pullback.fst p b) ≫ p = b := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hxK, Category.id_comp]
  have hK : IsTangentSurjectiveAt (pullback.snd p b) (pullback.snd q b) fK xK := by
    rintro t ⟨ht₁, ht₂⟩
    obtain ⟨s, hs₁, hs₂, hs₃⟩ := h _ hx (t ≫ pullback.fst q b)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, ht₁,
        specMap_algebraMap_dualNumber])
      (by rw [← Category.assoc, ht₂, Category.assoc, hfK₁, ← Category.assoc])
    refine ⟨pullback.lift s (dualNumberProjection K)
      (by rw [hs₁, specMap_algebraMap_dualNumber]), ⟨pullback.lift_snd _ _ _, ?_⟩, ?_⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hs₂]
      · rw [Category.assoc, pullback.lift_snd, hxK,
          dualNumberAugmentation_comp_dualNumberProjection]
    · apply pullback.hom_ext
      · rw [Category.assoc, hfK₁, ← Category.assoc, pullback.lift_fst, hs₃]
      · rw [Category.assoc, hfK₂, pullback.lift_snd, ht₁]
  have hmem := mem_smoothLocus_of_isTangentSurjectiveAt fK hfK₂ hxK hK
  apply hz
  rwa [show xK (IsLocalRing.closedPoint K) = z from pointOfClosedPoint_apply _ _ _ _] at hmem

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.Lie Langlands.GroupScheme.SchemeAction
open Langlands.GroupScheme.ActionStabilizer

/-- The Lie scheme of a smooth affine group over a field is smooth. -/
theorem smooth_lie_vectorScheme (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] : Smooth (vectorScheme G).hom := by
  unfold vectorScheme
  rw [DynamicSmooth.smooth_algSpec_iff]
  change Algebra.Smooth k (functionAlgebra G)
  have : Module.Finite k (identityCotangent G) := finite_identityCotangent G
  let e := SymmetricAlgebra.equivMvPolynomial (Module.finBasis k (identityCotangent G))
  exact Algebra.Smooth.of_equiv e.symm

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum} {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

/-- A section exhibits the base as a retract of the Lie scheme. -/
theorem IsKostantSection.smooth_base (hε : IsKostantSection p χ ε) :
    Smooth (toralBase k p.rootDatum).hom := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  have h := smooth_lie_vectorScheme G
  unfold vectorScheme at h
  exact AffineRetractGeometry.smooth_algSpec_retract ε χ hε.1

/-- Transversality along the section and translation give smoothness into all of `𝔤`. -/
theorem smooth_sectionOrbit (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hε : IsKostantSection p χ ε) : Smooth (sectionOrbit b ε).left := by
  have hs := p.isConnectedReductive.smooth
  have := smooth_lie_vectorScheme G
  have := smooth_tensor G.X (toralBase k p.rootDatum) hs hε.smooth_base
  apply smooth_of_tangent_over_algClosed (K := AlgebraicClosure k) _ (Over.w (sectionOrbit b ε))
  intro x hx
  exact sectionOrbit_tangent (K := AlgebraicClosure k) h hc hb hε (Over.homMk x hx)

/-- Given the image computation, descend smoothness of the second projection to the
characteristic map on the regular open. -/
theorem regularOrbit_of_range (hb : RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (hs : Smooth (sectionOrbit b ε).left)
    (he : Set.range (sectionOrbit b ε).left = (lieRegular p b : Set _)) :
    Smooth (regularCharacteristicMap p b χ).left ∧ SmoothSectionOrbit b ε (lieRegular p b) := by
  let f := liftToOpen (lieRegular p b) (sectionOrbit b ε) he.le
  let i := openSubschemeι (lieRegular p b)
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (lieRegular p b).ι)
  have hf : f ≫ i = sectionOrbit b ε := liftToOpen_comp _ _ _
  have hf' : f.left ≫ i.left = (sectionOrbit b ε).left := congrArg (fun a => a.left) hf
  have hsf : Smooth f.left := by
    refine MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Smooth)
      (IsPullback.of_horiz_isIso_mono
        (show CommSq (𝟙 _) f.left (sectionOrbit b ε).left i.left from ⟨by simp [hf']⟩)) hs
  have hsurj : Surjective f.left := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := he.ge (show i.left y ∈ lieRegular p b from y.property)
    refine ⟨x, i.left.isOpenEmbedding.injective ?_⟩
    change (f.left ≫ i.left) x = _
    rwa [hf']
  refine ⟨?_, he.le, hsf, hsurj⟩
  have hcomp : f ≫ regularCharacteristicMap p b χ = snd G.X (toralBase k p.rootDatum) := by
    rw [regularCharacteristicMap, ← Category.assoc, hf,
      sectionOrbit_comp_of_invariant (hχ.adjoint_hom b hb) hε.1]
  have := p.isConnectedReductive.smooth
  have : Smooth (f.left ≫ (regularCharacteristicMap p b χ).left) := by
    rw [← Over.comp_left, hcomp]
    exact inferInstanceAs (Smooth (pullback.snd G.X.hom (toralBase k p.rootDatum).hom))
  exact Langlands.AlgebraicGeometry.smooth_of_smooth_of_surjective_of_smooth_comp f.left _

end Langlands.Ngo

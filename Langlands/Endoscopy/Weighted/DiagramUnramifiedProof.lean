import Langlands.Endoscopy.Weighted.DiagramUnramified
import Langlands.Endoscopy.Weighted.DiagramUnramifiedToriProof
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.DiagramTwistedPointProof
import Langlands.Endoscopy.Weighted.DiagramFixedSubtorusProof
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.Weighted.TwistedSplitComponent

/-! # Proof of the unramified diagram with identity final conjugator -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField

universe u v

namespace DiagramUnramifiedProof

section Section

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The section `sectionOver K g` is the rational point of the base change
corresponding to the coefficient point `g`. -/
theorem sectionOver_eq (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K g = (baseChangeCoeffEquiv F K M).symm g := by
  apply (baseChangeCoeffEquiv F K M).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, GeometricLie.sectionOver,
    AffineWeil.sectionsCoeffEquiv_symm_left]
  exact ((congrArg (fun p => p.left)
    ((Lie.affineBaseChangeEquiv F K M K).apply_symm_apply g)).symm.trans
    (Lie.affineBaseChangeEquiv_left F K M K _)).symm

/-- `sectionOver` is natural for homomorphisms of group schemes. -/
theorem sectionOver_map {M N : GroupScheme (Spec (CommRingCat.of F))} (f : M ⟶ N)
    (g : M.affinePoints (CommAlgCat.of F K)) :
    GeometricLie.sectionOver K (M.affinePointsTarget f (CommAlgCat.of F K) g) =
      GeometricLie.sectionOver K g ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map f).hom.hom := by
  rw [sectionOver_eq, sectionOver_eq]
  apply (baseChangeCoeffEquiv F K N).injective
  rw [MulEquiv.apply_symm_apply]
  have h := baseChangeCoeffEquiv_map F K f ((baseChangeCoeffEquiv F K M).symm g)
  rw [MulEquiv.apply_symm_apply] at h
  rw [← h, rationalPoints.map_apply]

/-- Conjugation by a geometric point fixed by an endomorphism commutes with
the base change of that endomorphism. -/
theorem innerIso_sectionOver_comm {G : GroupScheme (Spec (CommRingCat.of F))} (θ : G ⟶ G)
    (g : G.affinePoints (CommAlgCat.of F K))
    (hg : G.affinePointsTarget θ (CommAlgCat.of F K) g = g) :
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
        (GeometricLie.sectionOver K g)).hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map θ =
      (GroupScheme.baseChange (algebraBaseMap F K)).map θ ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          (GeometricLie.sectionOver K g)).hom := by
  rw [Langlands.GroupScheme.innerIso_hom_comp, ← sectionOver_map, hg]

end Section

/-- A representative of a subgroup functor may be precomposed with an
isomorphism. -/
theorem isRepresentedBy_of_iso_comp {S : Scheme.{u}} {G H H' : GroupScheme S}
    {Φ : SubgroupFunctor G} (e : H' ≅ H) {i : H ⟶ G} (h : Φ.IsRepresentedBy (e.hom ≫ i)) :
    Φ.IsRepresentedBy i := by
  refine ⟨?_, ?_⟩
  · have : Mono (e.hom ≫ i).hom.hom := h.1
    have hi : i = e.inv ≫ (e.hom ≫ i) := by simp
    rw [hi, Grp.comp_hom_hom]
    infer_instance
  · rw [← SubgroupFunctor.range_iso_comp e i]
    exact h.2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The image of `g₀` in `G` is fixed by `θ`, since it factors through the
neutral fixed group. -/
theorem conjugator_fixed {ε : D.H.affinePoints 𝔸} (P : DiagramIntegralPair D ε) :
    D.G.affinePointsTarget D.θ.asIso.hom 𝔸
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀ := by
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
    Category.assoc, Category.assoc, D.neutral.comp_eq]

/-- Conjugation by `g₀` intertwines the automorphisms `β` of `S` and `α` of
the reference torus. -/
theorem intertwine {ε : D.H.affinePoints 𝔸} (P : DiagramIntegralPair D ε) :
    (𝔹).map P.β.asIso.hom ≫ CommGroupScheme.groupHom P.c.hom =
      CommGroupScheme.groupHom P.c.hom ≫ (𝔹).map D.α.asIso.hom := by
  have hcomm := innerIso_sectionOver_comm D.θ.asIso.hom _ (conjugator_fixed P)
  have hconj : CommGroupScheme.groupHom P.c.hom ≫ (𝔹).map D.t =
      (𝔹).map P.s ≫ (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver (SeparableClosure F)
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀))).hom := P.conjG
  have : Mono ((𝔹).map D.t).hom.hom :=
    (IsClosedSubgroup.baseChange (algebraBaseMap F (SeparableClosure F)) D.maxT.2.1).mono_overHom
  apply eq_of_comp_eq_of_mono ((𝔹).map D.t)
  rw [Category.assoc, hconj, ← Category.assoc, ← Functor.map_comp, ← P.restrict,
    Functor.map_comp, Category.assoc, ← hcomm, ← Category.assoc, ← hconj, Category.assoc,
    ← Functor.map_comp, D.restrict, Functor.map_comp, Category.assoc]

/-- The fixed regular direction of the reference torus transports to `S`
along the inverse torus identification. -/
theorem hasFixedRegularDirection {ε : D.H.affinePoints 𝔸} (P : DiagramIntegralPair D ε)
    (h : HasFixedRegularDirection D.t D.α) : HasFixedRegularDirection P.s P.β := by
  obtain ⟨ν, hfix, hreg⟩ := h
  let e := CommGroupScheme.toGrpIso P.c
  let c := ((𝔹).obj D.G).innerIso (GeometricLie.sectionOver (SeparableClosure F)
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 P.g₀))
  have hconj : e.hom ≫ (𝔹).map D.t = (𝔹).map P.s ≫ c.hom := P.conjG
  have hint : (𝔹).map P.β.asIso.hom ≫ e.hom = e.hom ≫ (𝔹).map D.α.asIso.hom := intertwine P
  have hinv : e.inv ≫ (𝔹).map P.β.asIso.hom = (𝔹).map D.α.asIso.hom ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hint, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hts : (𝔹).map D.t ≫ c.inv = e.inv ≫ (𝔹).map P.s := by
    rw [Iso.comp_inv_eq, Category.assoc, ← hconj, Iso.inv_hom_id_assoc]
  refine ⟨ν ≫ P.c.inv, ?_, ?_⟩
  · change CommGroupScheme.groupHom ν ≫ e.inv ≫ (𝔹).map P.β.asIso.hom =
      CommGroupScheme.groupHom ν ≫ e.inv
    rw [hinv, ← Category.assoc, hfix]
  · change (torusCentralizer (CommGroupScheme.groupHom ν ≫ e.inv ≫ (𝔹).map P.s)).IsRepresentedBy
      ((𝔹).map P.s)
    have h' := hreg.torusCentralizer_of_iso_square
      (b := CommGroupScheme.groupHom ν ≫ e.inv ≫ (𝔹).map P.s) (Iso.refl _) c.symm
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc, hts])
    rw [Iso.symm_hom, hts] at h'
    exact isRepresentedBy_of_iso_comp e.symm h'

end DiagramUnramifiedProof

open DiagramUnramifiedProof in
/-- The unramified diagram is assembled from the two rational tori, the
integral torsion coordinate, the twisted point and the neutral fixed torus. -/
theorem diagramUnramified_of_components
    (hTori : DiagramUnramifiedToriStatement.{u})
    (hCoord : DiagramTorsionCoordinateStatement.{u})
    (hPoint : DiagramTwistedPointStatement.{u, v})
    (hFixed : DiagramFixedSubtorusStatement.{u}) :
    DiagramUnramifiedStatement.{u, v} := by
  intro F _ _ _ _ _ D hbound hdir _ Z X B O ε hunit htors hrat
  obtain ⟨P⟩ := hTori D ε hunit htors (fun σ => by
    rw [hrat σ, mul_inv_cancel_right]
    exact Z.centerH σ)
  obtain ⟨A⟩ := hCoord Z hrat P
  obtain ⟨Q⟩ := hPoint hbound O A
  obtain ⟨W⟩ := hFixed F D.G D.redG D.M D.redM hbound Q.twist.α
    ⟨Q.twist.m, Q.twist.pos, Q.twist.tame, Q.twist.power⟩ Q.integral Q.twist.D Q.twist.i
    Q.model Q.twist.neutral Q.intersection P.S P.s P.MS P.β P.maxS P.modelS Q.restrict
    (hasFixedRegularDirection P hdir)
  exact ⟨⟨P, intertwine P, A, Q, W⟩⟩

/-- Existence of an unramified diagram with identity final conjugator. -/
theorem diagramUnramifiedStatement : DiagramUnramifiedStatement.{u, v} :=
  diagramUnramified_of_components diagramUnramifiedTori diagramTorsionCoordinate
    diagramTwistedPoint diagramFixedSubtorus

end Langlands.Endoscopy.Weighted

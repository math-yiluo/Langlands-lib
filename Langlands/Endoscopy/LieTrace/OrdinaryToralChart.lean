import Langlands.Endoscopy.LieTrace.OrdinaryImageToral
import Langlands.Endoscopy.Weighted.AlignedToral
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue

/-! # Rational charts and their Galois action at regular toral points -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel GroupScheme.StarActionIndependence
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- Attach a conjugating isomorphism and pinned coordinates to the rational chart. -/
structure OrdinaryToralChart (p : GaloisPinningData F K G)
    (X : ToralPoint (pinningDatum p) K) (x : Space G) where
  R : RegularChart x
  g : affinePoints G (CommAlgCat.of F K)
  e : p.toSplitPinning.torus ≅ (CBC).obj R.T
  conj : IsConjugatingIso p R.i g e
  coord : ∀ χ : characterLattice p.toSplitPinning.torus,
    (characterValue (e.inv ≫ χ) (R.geometricPoint K).val : DualNumber K).snd = X χ

namespace OrdinaryToralChart

variable {p : GaloisPinningData F K G} {X : ToralPoint (pinningDatum p) K} {x : Space G}

omit [LocallyOfFiniteType G.X.hom] in
private theorem conj_of_inverse (R : RegularChart x) (g : affinePoints G (CommAlgCat.of F K))
    (c : (CBC).obj R.T ≅ (CBC).obj p.torus) (hc : GeometricLie.ConjugatesTori K R.i p.inclusion g c) :
    IsConjugatingIso p R.i g⁻¹ c.symm := by
  have hc' : IsConjugatingPoint (C := (CBC).obj R.T) (C' := (CBC).obj p.torus)
      ((BC).map R.i) ((BC).map p.inclusion) (GeometricLie.sectionOver K g) c := hc.symm
  have he : CommGroupScheme.groupHom c.symm.hom ≫ (BC).map R.i =
      p.toSplitPinning.inclusion ≫ (((BC).obj G).innerIso (GeometricLie.sectionOver K g)⁻¹).hom :=
    hc'.inv.symm
  intro t
  refine (congrArg (fun f : p.toSplitPinning.torus.toGrp ⟶ (BC).obj G =>
    basePoints F K G (t ≫ f.hom.hom)) he).trans ?_
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_base,
    map_mul, map_mul, map_inv, map_inv, basePoints_sectionOver, map_inv, basePoints_sectionOver]

/-- A regular toral class supplies a chart for each of its rational points. -/
theorem nonempty [CharZero F] [IsAlgClosure F K] (hr : ToralRegular X)
    (hx : x ∈ stableToralClass p X) : Nonempty (OrdinaryToralChart p X x) := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have hrx := regularTorus_of_toral p hr hx
  obtain ⟨T, j, hm, hj⟩ := hrx.2
  let R : RegularChart x := ⟨T, j, hm, hj, hrx, elementCentralizerTangentFactor x.toMul j hj,
    targetMap_elementCentralizerTangentFactor x.toMul j hj⟩
  obtain ⟨v, hv, g, hg⟩ := hx
  obtain ⟨c, hc, -⟩ := (regularToralStabilizer p X hr x ⟨v, hv, g, hg⟩).2
    R.T R.i R.represents v hv g hg
  let e : p.toSplitPinning.torus ≅ (CBC).obj R.T := c.symm
  have he : IsConjugatingIso p R.i g⁻¹ e := conj_of_inverse (p := p) R g c hc
  have hpoint := (R.geometricPoint_iff he v).mpr (by rw [inv_inv]; exact hg)
  refine ⟨⟨R, g⁻¹, e, he, fun χ => ?_⟩⟩
  rw [← hpoint, ← hv, characterValue_comp]
  change (characterValue χ ((v.val ≫ (CommGroupScheme.groupHom e.hom).hom.hom) ≫
    (CommGroupScheme.groupHom e.inv).hom.hom) : DualNumber K).snd = _
  rw [← comp_groupHom_comp, Iso.hom_inv_id]
  change (characterValue χ (v.val ≫ 𝟙 _) : DualNumber K).snd = _
  rw [Category.comp_id]

variable (A : OrdinaryToralChart p X x)

/-- The Galois action on the chart differs from the pinned action by a Weyl element. -/
theorem weyl [IsAlgClosed K] (σ : K ≃ₐ[F] K) :
    ∃ w : p.toSplitPinning.rootDatum.weylGroup,
      ∀ χ : characterLattice p.toSplitPinning.torus,
        characterLattice.galoisRepresentation F K A.R.T σ (A.e.inv ≫ χ) =
          A.e.inv ≫ w.val.weightEquiv ((p.galoisAction σ).weightEquiv χ) := by
  have hg : IsConjugatingPoint (C := (CBC).obj p.torus) (C' := (CBC).obj A.R.T)
      ((BC).map p.inclusion) ((BC).map A.R.i) (GeometricLie.sectionOver K A.g) A.e :=
    A.conj.hom_eq.symm
  have hσ := hg.baseChange_descent (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) p.inclusion A.R.i
  obtain ⟨w, hw, hwχ⟩ := exists_weyl_of_isNormalizingPoint p.toSplitPinning
    (isNormalizingPoint_of_isConjugatingPoint p (hσ.mul hg.inv))
  refine ⟨⟨w, hw⟩, fun χ => ?_⟩
  change _ = A.e.inv ≫ w.weightMap (characterLattice.galoisRepresentation F K p.torus σ χ)
  rw [hwχ, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc,
    characterLattice.galoisRepresentation_apply, characterLattice.galoisRepresentation_apply]
  exact (descentTransport_inv_comp (T := p.torus) (T' := A.R.T) (algebraBaseMap F K)
    (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) A.e χ).symm

omit [LocallyOfFiniteType G.X.hom] in
/-- Equivariance of tangent evaluation follows from rationality of the chart point. -/
theorem eval_galois (σ : K ≃ₐ[F] K) (χ : characterLattice ((CBC).obj A.R.T)) :
    (characterValue (characterLattice.galoisRepresentation F K A.R.T σ χ)
      (A.R.geometricPoint K).val : DualNumber K).snd =
      σ (characterValue χ (A.R.geometricPoint K).val : DualNumber K).snd := by
  let z := A.R.geometricPoint K
  have hz : lieKernelMap A.R.T.toGrp σ.symm.toAlgHom (kernelBaseChangeEquiv F K A.R.T.toGrp K z) =
      kernelBaseChangeEquiv F K A.R.T.toGrp K z := by
    have hs : σ.symm.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K := by ext
    dsimp only [z, RegularChart.geometricPoint]
    rw [MulEquiv.apply_symm_apply, ← lieKernelMap_comp, hs]
  have h := GaloisPointComparison.characterValue_galoisRepresentation_untwist F K σ A.R.T χ
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) σ.symm.toAlgHom)
    (fun m => TrivSqZeroExt.ext (σ.symm_apply_apply m) (map_zero σ.symm))
    z.val z.val (congrArg Subtype.val hz)
  apply σ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact congrArg (fun t : (DualNumber K)ˣ => t.val.snd) h

/-- The same Weyl element describes the chart action and its effect on the toral point. -/
theorem weyl_eval [IsAlgClosed K] (σ : K ≃ₐ[F] K) :
    ∃ w : p.toSplitPinning.rootDatum.weylGroup,
      (∀ χ : characterLattice p.toSplitPinning.torus,
        characterLattice.galoisRepresentation F K A.R.T σ (A.e.inv ≫ χ) =
          A.e.inv ≫ w.val.weightEquiv ((p.galoisAction σ).weightEquiv χ)) ∧
      ∀ χ, X (w.val.weightEquiv ((p.galoisAction σ).weightEquiv χ)) = σ (X χ) := by
  obtain ⟨w, hw⟩ := A.weyl σ
  refine ⟨w, hw, fun χ => ?_⟩
  have h := A.eval_galois σ (A.e.inv ≫ χ)
  rw [hw, A.coord, A.coord] at h
  exact h

end OrdinaryToralChart
end Langlands.Endoscopy.LieTrace

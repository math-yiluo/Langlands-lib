import Langlands.Endoscopy.LieKernel.OrdinaryToralRational
import Langlands.Endoscopy.LieKernel.RegularCartan
import Langlands.Endoscopy.LieKernel.RelativeChartTransport
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoDifferential
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof
import Langlands.GroupScheme.Lie.ElementCentralizerTangent
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof

/-! # Rational charts with specified geometric coordinates -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrdinaryRational

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieTrace StableToralClassProof
open GroupScheme.StarActionIndependence
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

/-- The differential of a conjugating isomorphism takes the pinned coordinate to
    the geometric chart point exactly when the inverse conjugator diagonalizes the vector. -/
theorem geometricPoint_iff [IsAlgClosed K] {x : Space G} (X : RegularChart x)
    {p : GaloisPinningData F K G} {g : affinePoints G (CommAlgCat.of F K)}
    {e : p.toSplitPinning.torus ≅ (CBC).obj X.T} (he : IsConjugatingIso p X.i g e)
    (v : lieKernel p.toSplitPinning.torus.toGrp K) :
    targetMap (CommGroupScheme.groupHom e.hom) K v = X.geometricPoint K ↔
    adjoint G K g⁻¹ (lieKernelMapLinear G (Algebra.ofId F K) x) =
      kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning v) := by
  have := p.toSplitPinning.isSplitTorus.isAffineHom
  have : IsAffineHom X.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus X.maximal
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension p.isConnectedReductive
  have : Smooth G.X.hom := hG.smooth
  have : IsClosedImmersion ((BC).map X.i).hom.hom.left :=
    ((maximalTorusBaseChange F K G _ _ X.maximal.1 X.maximal.2.1).mp X.maximal).2.1
  have : Mono ((BC).map X.i).hom.hom := Over.mono_of_mono_left _
  have hx : targetMapLinear ((BC).map X.i) K (Additive.ofMul (X.geometricPoint K)) =
      (kernelBaseChangeLinearEquiv F K G K).symm (lieKernelMapLinear G (Algebra.ofId F K) x) := by
    have h := baseChange_targetMapLinear (K := K) X.i (Additive.ofMul X.t)
    have hp : targetMapLinear X.i F (Additive.ofMul X.t) = x := congrArg Additive.ofMul X.point
    rw [hp] at h
    exact h.symm
  let L := (kernelBaseChangeLinearEquiv F K G K) ∘ (targetMapLinear ((BC).map X.i) K)
  have hL : Function.Injective L := (kernelBaseChangeLinearEquiv F K G K).injective.comp
    (targetMapLinear_injective ((BC).map X.i) K)
  have hx' : L (Additive.ofMul (X.geometricPoint K)) = lieKernelMapLinear G (Algebra.ofId F K) x :=
    (congrArg (kernelBaseChangeLinearEquiv F K G K) hx).trans (LinearEquiv.apply_symm_apply _ _)
  have hv : L (targetMapLinear (CommGroupScheme.groupHom e.hom) K (Additive.ofMul v)) =
      adjoint G K g (kernelBaseChangeLinearEquiv F K G K (Ngo.toralVector p.toSplitPinning v)) := by
    refine (congrArg (kernelBaseChangeLinearEquiv F K G K)
      (he.targetMapLinear_eq (Additive.ofMul v))).trans ?_
    rw [kernelBaseChangeLinearEquiv_adjoint, GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver]
    rfl
  constructor
  · intro h
    have h' := hv.symm.trans ((congrArg L (congrArg Additive.ofMul h)).trans hx')
    rw [← h', adjoint_inv_apply]
  · intro h
    apply Additive.ofMul.injective
    apply hL
    refine hv.trans (Eq.trans ?_ hx'.symm)
    rw [← h, ← adjoint_mul_apply, mul_inv_cancel, map_one]
    rfl

/-- A rational chart together with a choice of conjugator and the resulting pinned vector. -/
structure PinnedChart (p : GaloisPinningData F K G)
    (t : lieKernel p.toSplitPinning.torus.toGrp K) (x : Space G) where
  R : RegularChart x
  g : affinePoints G (CommAlgCat.of F K)
  e : p.toSplitPinning.torus ≅ (CBC).obj R.T
  conj : IsConjugatingIso p R.i g e
  point : targetMap (CommGroupScheme.groupHom e.hom) K t = R.geometricPoint K

namespace PinnedChart

variable {p : GaloisPinningData F K G} {t : lieKernel p.toSplitPinning.torus.toGrp K} {x : Space G}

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

/-- A rational point diagonalized to a regular toral vector has a chart with this vector. -/
theorem nonempty [CharZero F] [IsAlgClosed K]
    (hr : ∀ i, coord t (p.toSplitPinning.rootDatum.root i) ≠ 0)
    (g : GeometricLie.Points K G)
    (hg : adjoint G K g (GeometricLie.extend K G x).val = Additive.ofMul
      (kernelBaseChangeEquiv F K G K (targetMap p.toSplitPinning.inclusion K t))) :
    Nonempty (PinnedChart p t x) := by
  have hfull : GeometricLie.FullToralCentralizer K p.inclusion
      (adjoint G K g (GeometricLie.extend K G x).val).toMul := by
    rw [hg]
    obtain ⟨u, hu, hunit⟩ := RegularCartan.exists_tangent_unit p (ξ := t) hr
    have h := GeometricLie.weylUnitCentralizer _ p.toSplitPinning
      (RegularCartan.weyl_unit p) t u hu hunit
    unfold GeometricLie.FullToralCentralizer
    change (elementCentralizer ((BC).obj G) ((kernelBaseChangeEquiv F K G K).symm
      (kernelBaseChangeEquiv F K G K (targetMap p.toSplitPinning.inclusion K t)))).IsRepresentedBy
        ((BC).map p.inclusion)
    rw [MulEquiv.symm_apply_apply]
    exact h
  obtain ⟨hrep, hconj⟩ := GeometricLie.toralConjugation G p.torus p.inclusion x g
    p.isMaximalTorus hfull
  have hx : Regular G x := by
    have : FiniteDimensional F (Space G) := Lie.finiteDimensional_lieKernel G
    obtain ⟨N, h0, hN⟩ := regularToralSemisimple G x
      ⟨K, inferInstance, inferInstance, p.toSplitPinning, t, hr, g, hg⟩
    exact ⟨RegularCartan.lieDiscriminant_ne_zero_of_aeval _ N h0 hN, hrep⟩
  obtain ⟨T, j, hm, hj⟩ := hrep
  let R : RegularChart x := ⟨T, j, hm, hj, hx, elementCentralizerTangentFactor x.toMul j hj,
    targetMap_elementCentralizerTangentFactor x.toMul j hj⟩
  obtain ⟨c, hc, -⟩ := hconj R.T R.i R.represents
  let e : p.toSplitPinning.torus ≅ (CBC).obj R.T := c.symm
  have he : IsConjugatingIso p R.i g⁻¹ e := conj_of_inverse (p := p) R g c hc
  exact ⟨⟨R, g⁻¹, e, he, (geometricPoint_iff R he t).mpr (by rw [inv_inv]; exact hg)⟩⟩

variable (A : PinnedChart p t x)

omit [LocallyOfFiniteType G.X.hom] in
theorem eval (χ : characterLattice p.toSplitPinning.torus) :
    coord (A.R.geometricPoint K) (A.e.inv ≫ χ) = coord t χ := by
  rw [← A.point]
  unfold coord
  rw [characterValue_comp]
  change (characterValue χ ((t.val ≫ (CommGroupScheme.groupHom A.e.hom).hom.hom) ≫
    (CommGroupScheme.groupHom A.e.inv).hom.hom) : DualNumber K).snd = _
  rw [← comp_groupHom_comp, Iso.hom_inv_id]
  change (characterValue χ (t.val ≫ 𝟙 _) : DualNumber K).snd = _
  rw [Category.comp_id]

include A in
/-- The full centralizer condition rules out vanishing of any pinned root. -/
theorem regular [IsSepClosure F K] (hG : IsConnectedReductive G) :
    ∀ i, coord t (p.toSplitPinning.rootDatum.root i) ≠ 0 := by
  let d := (RegularCartan.pinning K hG A.R.i A.R.maximal).toSplitPinning
  obtain ⟨w, hw⟩ := conjugatingIsoRoots F K G hG p A.R.T A.R.i A.R.maximal A.g A.e A.conj
    d.rootIndex d.rootDatum d.isRootDatum
  have hZ : (Lie.elementCentralizer G (targetMap A.R.i F A.R.t)).IsRepresentedBy A.R.i := by
    rw [A.R.point]
    exact A.R.represents
  intro i
  rw [← A.eval]
  change coord (A.R.geometricPoint K) (transportedRoot p A.e i) ≠ 0
  rw [(hw i).1]
  exact RegularCartan.rootValue_ne_zero K hG A.R.i A.R.maximal A.R.t hZ (w i)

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

include A in
/-- The Weyl correction on characters also transports the evaluations. -/
theorem weyl_eval [IsAlgClosed K] (σ : K ≃ₐ[F] K) :
    ∃ w : p.toSplitPinning.rootDatum.weylGroup,
      (∀ χ : characterLattice p.toSplitPinning.torus,
        characterLattice.galoisRepresentation F K A.R.T σ (A.e.inv ≫ χ) =
          A.e.inv ≫ w.val.weightEquiv ((p.galoisAction σ).weightEquiv χ)) ∧
      ∀ χ, coord t (w.val.weightEquiv ((p.galoisAction σ).weightEquiv χ)) = σ (coord t χ) := by
  obtain ⟨w, hw⟩ := A.weyl σ
  refine ⟨w, hw, fun χ => ?_⟩
  let z := A.R.geometricPoint K
  have hz : kernelBaseChangeEquiv F K A.R.T.toGrp K z =
      lieKernelMap A.R.T.toGrp σ.toAlgHom (kernelBaseChangeEquiv F K A.R.T.toGrp K z) := by
    have hs : σ.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F K := by ext
    dsimp only [z, RegularChart.geometricPoint]
    rw [MulEquiv.apply_symm_apply, ← lieKernelMap_comp, hs]
  have h := OrdinaryToralRational.eval_galois A.R.T σ z z hz (A.e.inv ≫ χ)
  dsimp only [z] at h
  rw [hw, A.eval, A.eval] at h
  exact h

end PinnedChart
end Langlands.Endoscopy.LieKernel.OrdinaryRational

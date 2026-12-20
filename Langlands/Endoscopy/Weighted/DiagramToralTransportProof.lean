import Langlands.Endoscopy.Weighted.DiagramToralTransport
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverLattice
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Transport of geometric toral Lie vectors along a twisted diagram: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison Opposite
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramToralTransportProof

open StableToralClassProof

set_option backward.isDefEq.respectTransparency false

/-- Postcomposition on dual-number kernels respects composition of homomorphisms. -/
theorem targetMap_comp {R : CommRingCat} {G H L : GroupScheme (Spec R)} (f : G ⟶ H)
    (g : H ⟶ L) (A : Type) [CommRing A] [Algebra R A] (t : lieKernel G A) :
    Lie.targetMap (f ≫ g) A t = Lie.targetMap g A (Lie.targetMap f A t) :=
  Subtype.ext (Category.assoc _ _ _).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The section over `K` given by the coefficient comparison is the section `sectionOver`. -/
theorem baseChangeCoeffEquiv_symm_eq_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (baseChangeCoeffEquiv F K M).symm g = GeometricLie.sectionOver K g := by
  apply (baseChangeCoeffEquiv F K M).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, GeometricLie.sectionOver,
    AffineWeil.sectionsCoeffEquiv_symm_left]
  exact (congrArg (fun p => p.left)
    ((Lie.affineBaseChangeEquiv F K M K).apply_symm_apply g)).symm.trans
    (Lie.affineBaseChangeEquiv_left F K M K _)

/-- The constant point of the comparison section is the original coefficient point. -/
theorem affineBaseChangeEquiv_constantPoint (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    Lie.affineBaseChangeEquiv F K M K ((baseChanged F K M).constantPoint
      ((baseChangeCoeffEquiv F K M).symm g)
        ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)))) = g := by
  rw [baseChangeCoeffEquiv_symm_eq_sectionOver]
  exact GeometricLie.affineBaseChangeEquiv_constantPoint_sectionOver M g

/-- Evaluation of the scalar-extended pairing is compatible with an identification of
cocharacters `e` and characters `ψ ↦ χ` that preserves the composites `l ≫ ψ`. -/
theorem toralPoint_transport (g n : DiagramPinned F K) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (x : K ⊗[ℤ] g.datum.Y) (χ : n.datum.X) (ψ : g.datum.X)
    (hψ : ∀ l : g.datum.Y, l ≫ ψ = e l ≫ χ) :
    diagramToralPoint g.datum K x ψ =
      diagramToralPoint n.datum K (e.toLinearMap.baseChange K x) χ := by
  induction x using TensorProduct.inductionOn with
  | tmul c l =>
    rw [LinearMap.baseChange_tmul, DiagramLieCoverLattice.toral_tmul,
      DiagramLieCoverLattice.toral_tmul]
    congr 2
    change g.pin.rootDatum.toLinearMap ψ l = n.pin.rootDatum.toLinearMap χ (e l)
    rw [g.pin.isRootDatum.1, n.pin.isRootDatum.1, latticePairing_apply, latticePairing_apply,
      hψ]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']

end DiagramToralTransportProof

open DiagramToralTransportProof StableToralClassProof in
/-- A single geometric vector controls all rational loci of the transported toral class. -/
theorem diagramToralTransport : DiagramToralTransportStatement := by
  intro F K _ _ _ _ _ M _ g i x
  obtain ⟨t₀, ht₀⟩ := exists_coord g.pin (diagramToralPoint g.datum K x)
  refine ⟨Additive.ofMul (Lie.kernelBaseChangeEquiv F K M K (Lie.targetMap i K t₀)), ?_, ?_⟩
  · ext Z
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htt : t = t₀ := coord_injective g.pin.isSplitTorus fun χ => (ht χ).trans (ht₀ χ).symm
      subst htt
      rfl
    · rintro rfl
      exact ⟨t₀, ht₀, rfl⟩
  · intro n f e N y hT X W
    obtain ⟨d, hd, a, haN, hsq⟩ := hT
    obtain ⟨t₁, ht₁⟩ := exists_coord n.pin X
    refine ⟨⟨_, t₁, ht₁, rfl⟩, fun Y => ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht, r, hr⟩
      exact ⟨_, ⟨t, ht, rfl⟩, r, hr⟩
    · rintro ⟨w, ⟨t, ht, rfl⟩, r, hr⟩
      exact ⟨t, ht, r, hr⟩
    · rintro w ⟨t, ht, rfl⟩
      have htd : Lie.targetMap (CommGroupScheme.groupHom d.hom) K t₀ = t :=
        coord_injective n.pin.toSplitPinning.isSplitTorus fun χ => by
          refine Eq.trans ?_ (ht χ).symm
          change (Lie.characterValue χ
            (t₀.val ≫ (CommGroupScheme.groupHom d.hom).hom.hom) : DualNumber K).snd = _
          rw [← Lie.characterValue_comp]
          exact (ht₀ (d.hom ≫ χ)).trans (toralPoint_transport g n e x χ (d.hom ≫ χ)
            fun l => (Category.assoc l d.hom χ).symm.trans (congrArg (· ≫ χ) (hd l)))
      have hval : Lie.targetMap ((GroupScheme.baseChange (algebraBaseMap F K)).map f) K
          (Lie.targetMap n.pin.toSplitPinning.inclusion K t) =
          Lie.targetMap ((baseChanged F K M).innerIso
            ((baseChangeCoeffEquiv F K M).symm (y * a))).hom K (Lie.targetMap i K t₀) := by
        rw [← htd, ← targetMap_comp, ← targetMap_comp, hsq, targetMap_comp]
      have hdf : Lie.targetMapLinear f K (Additive.ofMul (Lie.kernelBaseChangeEquiv F K n.group K
          (Lie.targetMap n.pin.toSplitPinning.inclusion K t))) =
          adjoint M K (y * a)
            (Additive.ofMul (Lie.kernelBaseChangeEquiv F K M K (Lie.targetMap i K t₀))) := by
        change Additive.ofMul (Lie.targetMap f K (Lie.kernelBaseChangeEquiv F K n.group K
          (Lie.targetMap n.pin.toSplitPinning.inclusion K t))) = _
        rw [← Lie.kernelBaseChangeEquiv_target, hval]
        change Lie.kernelBaseChangeLinearEquiv F K M K
          (Lie.targetMapLinear ((baseChanged F K M).innerIso
            ((baseChangeCoeffEquiv F K M).symm (y * a))).hom K
              (Additive.ofMul (Lie.targetMap i K t₀))) = _
        rw [Lie.targetMapLinear_innerIso, Lie.kernelBaseChangeLinearEquiv_adjoint,
          affineBaseChangeEquiv_constantPoint]
        rfl
      refine ⟨a, haN, ?_⟩
      rw [hdf, ← adjoint_mul_apply, inv_mul_cancel_left]

end Langlands.Endoscopy.Weighted

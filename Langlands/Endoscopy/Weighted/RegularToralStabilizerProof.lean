import Langlands.Endoscopy.Weighted.RegularToralStabilizer
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.GoodCharacteristicProof

/-! # The maximal torus of a rational point of a regular Lie class: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo Langlands.Endoscopy.LocalDuality
open Langlands.Endoscopy.Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.RegularToralStabilizerProof

set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local instance baseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- In characteristic zero the order of the Weyl group of the pinned root datum
is a unit of the extension field. -/
theorem weyl_unit [CharZero F] (d : GaloisPinningData F K G) :
    IsUnit (Nat.card d.toSplitPinning.rootDatum.weylGroup : K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : Finite d.toSplitPinning.rootDatum.weylGroup := finite_weylGroup _
  exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit

/-- A tangent vector of the pinned torus with regular character coordinates has
a toral evaluation point with unit root discriminant. -/
theorem exists_tangent_unit (d : GaloisPinningData F K G) {X : ToralPoint (pinningDatum d) K}
    (hX : ToralRegular X) {t : lieKernel d.toSplitPinning.torus.toGrp K}
    (ht : ∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) :
    ∃ x : toralAlgebra K (characterLattice d.toSplitPinning.torus) →ₐ[K] K,
      IsToralTangent t x ∧ IsUnit (x (rootDiscriminant K d.toSplitPinning.rootDatum).val) := by
  classical
  obtain ⟨e, he, _⟩ := toralTangent K d.toSplitPinning.torus d.toSplitPinning.isSplitTorus
  refine ⟨e K t, he K t, ?_⟩
  let := Fintype.ofFinite d.toSplitPinning.rootIndex
  rw [rootDiscriminant_val, map_prod]
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_).isUnit
  rw [he K t, ht]
  exact hX i

/-- The pinned torus represents the full centralizer of the image of a regular
tangent vector, on the group over the extension field. -/
theorem fullToralCentralizer [CharZero F] (d : GaloisPinningData F K G)
    {X : ToralPoint (pinningDatum d) K} (hX : ToralRegular X)
    {t : lieKernel d.toSplitPinning.torus.toGrp K}
    (ht : ∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) :
    FullToralCentralizer K d.inclusion
      (Lie.kernelBaseChangeEquiv F K G K (Lie.targetMap d.toSplitPinning.inclusion K t)) := by
  obtain ⟨x, hx, hu⟩ := exists_tangent_unit d hX ht
  have h := weylUnitCentralizer _ d.toSplitPinning (weyl_unit d) t x hx hu
  unfold FullToralCentralizer
  dsimp only
  rw [MulEquiv.symm_apply_apply]
  exact h

end Langlands.Endoscopy.Weighted.RegularToralStabilizerProof

namespace Langlands.Endoscopy.Weighted

open RegularToralStabilizerProof

/-- A rational point of a regular toral Lie class has a maximal torus as full
centralizer, identified with the pinned torus by each conjugator. -/
theorem regularToralStabilizer : RegularToralStabilizerStatement := by
  intro F K _ _ _ _ _ G _ _ d X hX Y hY
  have hfull : ∀ t : lieKernel d.toSplitPinning.torus.toGrp K,
      (∀ χ, (Lie.characterValue χ t.val : DualNumber K).snd = X χ) →
      ∀ g : Lie.AffinePoints G K,
      adjoint G K g (extend K G Y).val = Additive.ofMul
        (Lie.kernelBaseChangeEquiv F K G K (Lie.targetMap d.toSplitPinning.inclusion K t)) →
      FullToralCentralizer K d.inclusion (adjoint G K g (extend K G Y).val).toMul := by
    intro t ht g hg
    rw [hg]
    exact fullToralCentralizer d hX ht
  obtain ⟨t₀, ht₀, g₀, hg₀⟩ := hY
  refine ⟨(toralConjugation G d.torus d.inclusion Y g₀ d.isMaximalTorus
      (hfull t₀ ht₀ g₀ hg₀)).1, fun T j hj t ht g hg => ?_⟩
  exact (toralConjugation G d.torus d.inclusion Y g d.isMaximalTorus (hfull t ht g hg)).2 T j hj

end Langlands.Endoscopy.Weighted

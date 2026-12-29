import Langlands.Endoscopy.Generic.OrdinaryRegular
import Langlands.Endoscopy.Weighted.AlignedToral
import Langlands.Endoscopy.LieKernel.RepresentativesProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # Regularity of transferred rows by pullback of roots -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace LocalDuality Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

namespace OrdinaryRegular
variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {G S H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G S H)

private theorem pullback (hc : C.CarriesRoots)
    (a : C.pinH.toSplitPinning.torus ≅ C.pinS.toSplitPinning.torus)
    (ha : ∀ t : cocharacterLattice C.pinH.toSplitPinning.torus, t ≫ a.hom = C.ell t)
    (i : C.pinH.toSplitPinning.rootIndex) :
    ∃ j, C.pinH.toSplitPinning.rootDatum.root i = a.hom ≫ C.pinS.toSplitPinning.rootDatum.root j := by
  obtain ⟨j, -, h⟩ := hc i
  refine ⟨j, C.pinH.isSplitTorus.hom_ext_of_cocharacters_over_field ?_⟩
  intro y
  apply (gmEndEquiv K).injective
  specialize h y
  rw [C.pinH.toSplitPinning.isRootDatum.1, C.pinS.toSplitPinning.isRootDatum.1, ← ha] at h
  simpa only [latticePairing, LinearMap.mk₂_apply, Category.assoc] using h

private theorem regular [CharZero F] [IsAlgClosure F K] (hc : C.CarriesRoots)
    (y : Space H) (hy : y ∈ C.Rows) : Regular H y := by
  obtain ⟨g,v,a,ha,hg,hv⟩ := hy
  let X : ToralPoint (pinningDatum C.pinH) K :=
    (AddMonoidHom.mk' (fun χ : characterLattice C.pinH.toSplitPinning.torus =>
      (Lie.characterValue χ v.val : DualNumber K).snd) (by
      intro χ ψ
      rw [IndependentWeightProduct.characterValue_add, Units.val_mul, TrivSqZeroExt.snd_mul,
        DiagramLieCoverTorus.cv_fst v, DiagramLieCoverTorus.cv_fst v,
        one_smul, MulOpposite.op_one, one_smul, add_comm])).toIntLinearMap
  apply regularTorus_of_toral C.pinH (X := X) _ ⟨v, fun _ => rfl, g, hg⟩
  intro i
  obtain ⟨j, hj⟩ := pullback C hc a ha i
  change (Lie.characterValue (C.pinH.toSplitPinning.rootDatum.root i) v.val : DualNumber K).snd ≠ 0
  rw [hj, Lie.characterValue_comp]
  exact hv j

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem stable_row (y : Space H) (hy : y ∈ C.Rows) (v : Space H)
    (hv : v ∈ stable H K y) : v ∈ C.Rows := by
  obtain ⟨h,t,a,ha,hh,ht⟩ := hy
  obtain ⟨g,hg⟩ := hv
  refine ⟨h * g⁻¹,t,a,ha,?_,ht⟩
  rw [adjoint_mul_apply, ← hg, adjoint_inv_apply, hh]

end OrdinaryRegular

theorem ordinaryRegular : OrdinaryRegularStatement := by
  intro F K _ _ _ _ _ _ _ _ G S H _ _ _ _ _ _ C D hc hd
  have image : ∀ y x, D.image y x → Regular G x ∧ Regular H y := by
    intro y x h
    obtain ⟨d⟩ := (hd.2.1 y x).mp h
    exact ⟨d.X.regular, d.target.Y.regular⟩
  refine ⟨image, ?_, ?_⟩
  · intro y hy v hv
    rw [hd.1] at hy ⊢
    have h := OrdinaryRegular.stable_row C y hy v hv
    exact ⟨h, OrdinaryRegular.regular C hc v h⟩
  · constructor
    · intro h
      exact ⟨fun y hy => (h.1 y hy).1, fun x hx => (h.2 x hx).1⟩
    · rintro ⟨h₁,h₂⟩
      refine ⟨fun y hy => ⟨h₁ y hy, stableReps (K := K) H y ?_⟩,
        fun x hx => ⟨h₂ x hx, fun y hy => stableReps (K := K) H y (image y x hy).2⟩⟩
      rw [hd.1] at hy
      exact OrdinaryRegular.regular C hc y hy

end Langlands.Endoscopy.Generic

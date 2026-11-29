import Langlands.Global.AdelicEisensteinAmbientParametersProof
import Langlands.Global.AdelicWeakBruhatUnitaryAssembly

/-! # Weyl-transported exponents evaluated on the target split component -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints RealTorusSpace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)

/-- The Weyl transport of a parameter of the source intersection, restricted to the
positive split component of the full target and expressed as a target parameter. -/
def targetSplitWeylParameter (w : b.Index) :
    ComplexCharacterParameter F (fam.P (b.sourceIndex w)) →ₗ[ℂ] ComplexCharacterParameter F (fam.P J) :=
  (fam.nestedSplitParameter (b.targetIndex_le w)).comp
    (weylParameter (fam.l (b.sourceIndex w)) (b.piece w).conjugation (b.targetLeviRetraction w))

theorem targetSplitWeylParameter_parameterRestrict (w : b.Index)
    (lam : ComplexCharacterParameter F (fam.P I)) :
    b.targetSplitWeylParameter w (parameterRestrict (b.piece w).source.inclusion lam) =
      b.targetWeylParameter w lam :=
  rfl

/-- If a torus point and a point of the target split component have the same ambient
image, the real pairing of the restricted Weyl parameter is the pairing of its ambient
Weyl transport with the torus logarithm. -/
def BruhatSplitLogPairingStatement : Prop :=
  ∀ (w : b.Index) (mu : ComplexCharacterParameter F (fam.P (b.sourceIndex w)))
    (x : fam.positiveSplitComponent J)
    (t : AdelicGroupPoints F fam.T.toGrp),
    map F (fam.P J) G (fam.p J) x.val = map F fam.T.toGrp G fam.i t →
    realParameterPairing F (fam.P J)
      (parameterRealPart F (fam.P J) (b.targetSplitWeylParameter w mu))
      (characterLog F (fam.P J) x.val) =
    realParameterPairing F fam.T.toGrp
      (relativeWeylRealCharacterAction fam.i w.val
        (fam.chamberEmbedding (b.sourceIndex w) (parameterRealPart F (fam.P (b.sourceIndex w)) mu)))
      (characterLog F fam.T.toGrp t)

set_option maxHeartbeats 1500000 in
theorem bruhatSplitLogPairing : b.BruhatSplitLogPairingStatement := by
  intro w mu x t hx
  let It := b.targetIndex w
  let Is := b.sourceIndex w
  let tQ := fam.torus It ≫ fam.l It
  let nu := weylParameter (fam.l Is) (b.piece w).conjugation (b.targetLeviRetraction w) mu
  let : IsClosedImmersion (fam.p It).hom.hom.left := fam.isClosedImmersion_p It
  have hmap : map F fam.T.toGrp (fam.P It) tQ t = (fam.splitLift (b.targetIndex_le w) x).val := by
    apply (isClosedEmbedding_map F (fam.P It) G (fam.p It)).injective
    rw [fam.map_splitLift, ← map_comp_apply_of_hom, show tQ ≫ fam.p It = fam.i by
      simpa only [tQ, Category.assoc] using fam.torus_comp It]
    exact hx.symm
  have hpower : parameterPower F (fam.P J) (b.targetSplitWeylParameter w mu) x.val =
      parameterPower F fam.T.toGrp (parameterRestrict tQ nu) t := by
    change parameterPower F (fam.P J) (fam.nestedSplitParameter (b.targetIndex_le w) nu) x.val = _
    rw [fam.parameterPower_nestedSplitParameter, parameterPower_parameterRestrict, hmap]
  have heval := congrArg (fun z : ℂ => ‖z‖) hpower
  simp only [parameterPower, Complex.norm_exp, complexParameterPairing_re, Real.exp_eq_exp,
    parameterRealPart_pullback] at heval
  have hconj : fam.chamberEmbedding It (parameterRealPart F (fam.P It) nu) =
      relativeWeylRealCharacterAction fam.i w.val
        (fam.chamberEmbedding Is (parameterRealPart F (fam.P Is) mu)) := by
    have hpOver : Mono (fam.p Is).hom.hom := by
      let := (fam.isCompatible Is).parabolic.isClosedSubgroup.mono
      exact Over.mono_of_mono_left _
    let : Mono (fam.p Is) := (Grp.forget _).mono_of_mono_map (f := fam.p Is) hpOver
    have h := eisensteinAmbientWeylParameter F G (fam.P Is) (fam.M Is) (fam.P It) (fam.M It)
      fam.T fam.i (fam.p Is) (fam.l Is) (fam.p It) (fam.l It) (fam.torus Is) (fam.torus It)
      (b.targetLeviRetraction w) (b.lift w) (b.piece w).conjugation (fam.torus_comp Is)
      (fam.torus_comp It) (b.targetLeviRetraction_comp w) (b.piece w).weylLevi mu
    rw [b.lift_spec w] at h
    exact h
  have hpull (m : RealCharacterParameter F (fam.P It)) :
      (realCharacterParameterPullback tQ m : Vstar fam.T) = fam.chamberEmbedding It m := by
    induction m using TensorProduct.inductionOn with
    | tmul r χ => rfl
    | add y z hy hz => simp only [map_add, hy, hz]
  exact heval.trans (congrArg (fun param : Vstar fam.T =>
    realParameterPairing F fam.T.toGrp param (characterLog F fam.T.toGrp t))
      ((hpull _).trans hconj))

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

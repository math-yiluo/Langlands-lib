import Langlands.Endoscopy.TorusLLC.FundamentalComparison
import Langlands.Endoscopy.MW.WeilPullbackProof

/-! # The full torus correspondence in fundamental-group coordinates -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality MW
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* Gal(AlgebraicClosure F/F))

section Parameters

variable (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- A central parameter of a torus and a continuous cocycle in cocharacter
coordinates determine one another, even before taking cohomology. -/
def cocharacterCocycleEquiv :
    CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting ≃*
      ordinaryCocycles (torusAction F (AlgebraicClosure F) T) ρ :=
  MulEquiv.ofBijective (cocharacterCocycle ρ T hT)
    (MW.cocyclePull_bijective _ ρ (torusFundamental F (AlgebraicClosure F) T hT).1).1

@[simp] theorem cocharacterCocycleEquiv_apply
    (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    cocharacterCocycleEquiv ρ T hT a = cocharacterCocycle ρ T hT a := rfl

theorem cocharacterCocycle_sameParameter_iff
    (a b : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    SameParameter ρ (cocharacterCocycle ρ T hT a) (cocharacterCocycle ρ T hT b) ↔
      SameParameter ρ a b :=
  ⟨(MW.cocyclePull_bijective _ ρ (torusFundamental F (AlgebraicClosure F) T hT).1).2 a b,
    MW.sameParameter_pull _ ρ a b⟩

theorem cocharacterCocycle_bounded_iff
    (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    IsBoundedCochain (cocharacterCocycle ρ T hT a).val ↔ IsBoundedCochain a.val := by
  let f := torusToFundamental F (AlgebraicClosure F) T hT
  have hf : Function.Bijective f := (torusFundamental F (AlgebraicClosure F) T hT).1
  let g := intertwiningInverse f hf
  constructor
  · rintro ⟨U, hU, hu⟩
    refine ⟨_, hU.image (MW.analyticPull g).continuous, fun w => ⟨_, hu w, ?_⟩⟩
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro y
    exact congrArg (fun x => AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd x))
      ((LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply y.toAdd)
  · rintro ⟨U, hU, hu⟩
    exact ⟨_, hU.image (MW.analyticPull f).continuous, fun w => ⟨_, hu w, rfl⟩⟩

end Parameters

section Characters

variable [TopologicalSpace F] (L : Correspondence ρ) (hL : IsNaturalCorrespondence ρ L)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- Recover the affine-point character of any cocharacter cocycle from the torus law. -/
theorem toTorusLaw_assign_symm
    (z : ordinaryCocycles (torusAction F (AlgebraicClosure F) T) ρ) (x : TorusPoints F T) :
    (toTorusLaw ρ L hL).assign T hT ((cocharacterCocycleEquiv ρ T hT).symm z)
      ((rationalPointsMulEquiv T).symm x) = L T hT z x := by
  rw [toTorusLaw_assign, ← cocharacterCocycleEquiv_apply, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

/-- The image of the law is all continuous characters in the rational-point topology. -/
theorem toTorusLaw_surjective (χ : rationalPoints T.toGrp →* ℂˣ)
    (hχ : PointContinuous hT.isConnectedReductive_of_fieldSplitting χ) :
    ∃ a, (toTorusLaw ρ L hL).assign T hT a = χ := by
  let χ' : TorusPoints F T →ₜ* ℂˣ :=
    { χ.comp (rationalPointsMulEquiv T).symm.toMonoidHom with
      continuous_toFun := by
        let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
        let := isAffine_of_isAffineHom T.toGrp.X.hom
        let := rationalPointTopology F T.toGrp.X
        let : TopologicalSpace
            (GroupScheme.affinePoints T.toGrp (CommAlgCat.of (CommRingCat.of F) F)) :=
          GroupScheme.affinePointsTopologicalSpace T.toGrp _
        exact (show Continuous χ from hχ).comp
          (rationalPointsAffineHomeomorph T.toGrp).continuous_invFun }
  obtain ⟨z, hz⟩ := (hL.1 T hT).1 χ'
  obtain ⟨a, ha⟩ := (cocharacterCocycleEquiv ρ T hT).surjective z
  refine ⟨a, MonoidHom.ext fun x => ?_⟩
  rw [toTorusLaw_assign, ← cocharacterCocycleEquiv_apply, ha, hz]
  exact congrArg χ ((rationalPointsMulEquiv T).symm_apply_apply x)

theorem toTorusLaw_assign_eq_iff
    (a b : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    (toTorusLaw ρ L hL).assign T hT a = (toTorusLaw ρ L hL).assign T hT b ↔
      SameParameter ρ a b := by
  refine ⟨fun h => ?_, (toTorusLaw ρ L hL).congr T hT a b⟩
  apply (cocharacterCocycle_sameParameter_iff ρ T hT a b).mp
  apply ((hL.1 T hT).2.1 _ _).mp
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := (rationalPointsMulEquiv T).surjective x
  exact DFunLike.congr_fun h y

theorem toTorusLaw_unitary_iff
    (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) :
    (∀ x, ‖((toTorusLaw ρ L hL).assign T hT a x : ℂ)‖ = 1) ↔ IsBoundedCochain a.val := by
  rw [← cocharacterCocycle_bounded_iff ρ T hT, (hL.1 T hT).2.2]
  symm
  apply (rationalPointsMulEquiv T).surjective.forall

/-- Evaluation of the torus law on a Weil restriction at the unit given by reciprocity.
The identity cocharacter is read in the algebraic fundamental group. -/
theorem toTorusLaw_induced (r : Reciprocity ρ) (hn : IsInducedNormalized ρ r L)
    (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]
    (a : CentralParameters ρ (inducedTorus_isTorus E).isConnectedReductive_of_fieldSplitting)
    (w : weilSubgroup ρ E) :
    (toTorusLaw ρ L hL).assign (inducedTorus E) (inducedTorus_isTorus E) a
      ((rationalPointsMulEquiv (inducedTorus E)).symm ((inducedPointsEquiv E).symm (r E w))) =
      AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd
        (torusToFundamental F (AlgebraicClosure F) (inducedTorus E) (inducedTorus_isTorus E)
          (identityCocharacter E))) := by
  rw [toTorusLaw_assign, MulEquiv.apply_symm_apply, hn E]
  rfl

end Characters

end Langlands.Endoscopy.TorusLLC

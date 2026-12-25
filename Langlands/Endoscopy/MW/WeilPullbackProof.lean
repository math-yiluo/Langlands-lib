import Langlands.Endoscopy.MW.WeilPullback
import Langlands.Endoscopy.LocalDuality.CocenterInvariantProof
import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupFunctorProof
import Langlands.GroupScheme.Torus.CentralRigidityReduction

/-! # Contravariance of central Weil parameters and reduction to the cocenter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open AlgebraicFundamentalGroup Representation Multiplicative Cover

section Modules
variable {Γ M N : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {σ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : IntertwiningMap σ τ)
  {W : Type} [Group W] [TopologicalSpace W] (ρ : W →ₜ* Γ)

omit [TopologicalSpace Γ] in
theorem analyticPull_smul (s : Γ) (χ : AnalyticDual τ) :
    analyticPull f (s • χ) = s • analyticPull f χ := by
  apply (AnalyticDual.character σ).injective
  apply MonoidHom.ext
  intro y
  change AnalyticDual.character τ χ (ofAdd (τ s⁻¹ (f y.toAdd))) =
    AnalyticDual.character τ χ (ofAdd (f (σ s⁻¹ y.toAdd)))
  rw [f.isIntertwining]

theorem sameParameter_pull (a b : ordinaryCocycles τ ρ) (h : SameParameter ρ a b) :
    SameParameter ρ (cocyclePull f ρ a) (cocyclePull f ρ b) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨analyticPull f z, fun w => ?_⟩
  change analyticPull f (b.val w) = analyticPull f z * analyticPull f (a.val w) *
    (ρ w • (analyticPull f z)⁻¹)
  rw [hz w, map_mul, map_mul, analyticPull_smul, map_inv]

private theorem pull_inverse (g : IntertwiningMap τ σ) (h : ∀ x, f (g x) = x)
    (a : ordinaryCocycles τ ρ) : cocyclePull g ρ (cocyclePull f ρ a) = a := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro w
  apply (AnalyticDual.character τ).injective
  apply MonoidHom.ext
  intro y
  exact congrArg (fun x => AnalyticDual.character τ (a.val w) (ofAdd x)) (h y.toAdd)

theorem cocyclePull_bijective (hf : Function.Bijective f) :
    Function.Bijective (cocyclePull f ρ) ∧
    ∀ a b, SameParameter ρ (cocyclePull f ρ a) (cocyclePull f ρ b) → SameParameter ρ a b := by
  let g := LocalDuality.intertwiningInverse f hf
  have l := pull_inverse f ρ g (fun x =>
    (LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply x)
  have r := pull_inverse g ρ f (fun x =>
    (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_apply x)
  refine ⟨⟨Function.LeftInverse.injective l, Function.RightInverse.surjective r⟩, ?_⟩
  intro a b hab
  have h := sameParameter_pull g ρ _ _ hab
  rwa [l, l] at h

end Modules

variable {F : Type} [Field F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)

theorem inducedMap_zero (x) : inducedMap hG hH 0 x = 0 := by
  let a := chosenChoice F G hG
  let b := chosenChoice F H hH
  have hf : a.IsTorusFactorization (AlgebraicClosure F) b 0 0 := by
    unfold Choice.IsTorusFactorization
    rw [CentralRigidity.baseChange_map_zero]
    apply Grp.hom_ext
    let B := GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))
    change (B.map a.inclusion).hom.hom ≫ 1 = 1 ≫ (B.map b.inclusion).hom.hom
    rw [MonObj.comp_one, MonObj.one_comp]
  obtain ⟨ν, rfl⟩ := (a.corootImage (AlgebraicClosure F)).mkQ_surjective x
  refine ((algebraicFundamentalGroupMap F (AlgebraicClosure F) G H hG hH a b 0).2.1.2
    b 0 hf ν).trans ?_
  simp

theorem weilPullback_spec : WeilPullbackStatement := by
  intro F _ _ W _ _ ρ G H hG hH
  let a := chosenChoice F G hG
  let b := chosenChoice F H hH
  have laws := algebraicFundamentalGroupFunctor F (AlgebraicClosure F)
  refine ⟨?_, ?_, ?_, fun f => sameParameter_pull (inducedMap hG hH f) ρ, ?_⟩
  · intro z
    have h := (laws.1 G hG a a).trans
      ((algebraicFundamentalGroupComparison F (AlgebraicClosure F) G hG).2.1 a)
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro y
    exact congrArg (fun x => AnalyticDual.character _ (z.val w) (ofAdd x))
      (LinearMap.congr_fun h y.toAdd)
  · intro z
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro y
    change AnalyticDual.character _ (z.val w) (ofAdd (inducedMap hG hH 0 y.toAdd)) = 1
    rw [inducedMap_zero, ofAdd_zero, map_one]
  · intro J hJ f g z
    have h := laws.2 G H J hG hH hJ a b (chosenChoice F J hJ) f g
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro y
    exact congrArg (fun x => AnalyticDual.character _ (z.val w) (ofAdd x))
      (LinearMap.congr_fun h.symm y.toAdd)
  · intro D i hi hD T hT q hq
    exact cocyclePull_bijective (inducedMap hG hT.isConnectedReductive_of_fieldSplitting q) ρ
      (LocalDuality.cocenterClasses LocalDuality.torusFundamental F (AlgebraicClosure F)
        G D hG i hi hD T hT q hq).1

end Langlands.Endoscopy.MW

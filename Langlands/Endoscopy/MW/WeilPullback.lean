import Langlands.Endoscopy.Cover.Torus
import Langlands.Endoscopy.LocalDuality.CocenterClasses
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof

/-! # Pullback of central Weil parameters along reductive morphisms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open AlgebraicFundamentalGroup Representation Multiplicative Cover

section Modules
variable {Γ M N : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {σ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : IntertwiningMap σ τ)
  {W : Type} [Group W] [TopologicalSpace W] (ρ : W →ₜ* Γ)

/-- Pullback on the complex dual with the topology of pointwise evaluation. -/
def analyticPull : AnalyticDual τ →ₜ* AnalyticDual σ where
  toFun χ := (AnalyticDual.character τ χ).comp f.toLinearMap.toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    apply (continuous_induced_rng (f := AnalyticDual.coordinates σ)).mpr
    refine continuous_pi fun y => ?_
    exact (continuous_apply (f y)).comp
      (show Continuous (AnalyticDual.coordinates τ) from continuous_induced_dom)

/-- Pullback on continuous cocycles. -/
def cocyclePull : ordinaryCocycles τ ρ →* ordinaryCocycles σ ρ where
  toFun a := ⟨⟨fun w => analyticPull f (a.val w), (analyticPull f).continuous.comp a.val.continuous⟩,
    by
      intro u v
      change analyticPull f (a.val (u * v)) = analyticPull f (a.val u) *
        (ρ u • analyticPull f (a.val v))
      rw [a.property u v, map_mul]
      congr 1
      apply (AnalyticDual.character σ).injective
      apply MonoidHom.ext
      intro y
      change AnalyticDual.character τ (a.val v) (ofAdd (τ (ρ u)⁻¹ (f y.toAdd))) =
        AnalyticDual.character τ (a.val v) (ofAdd (f (σ (ρ u)⁻¹ y.toAdd)))
      rw [f.isIntertwining]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Equality up to a single dual coboundary. -/
def SameParameter (a b : ordinaryCocycles σ ρ) : Prop :=
  ∃ z : AnalyticDual σ, ∀ w, b.val w = z * a.val w * (ρ w • z⁻¹)

end Modules

variable {F : Type} [Field F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)

/-- The group of continuous central cocycles, in fundamental group coordinates. -/
abbrev CentralParameters := ordinaryCocycles (fundamentalGroupGalois F G (AlgebraicClosure F) hG) ρ

variable [CharZero F]

/-- The Galois-equivariant map induced on algebraic fundamental groups. -/
def inducedMap (f : G ⟶ H) : IntertwiningMap (fundamentalGroupGalois F G (AlgebraicClosure F) hG)
    (fundamentalGroupGalois F H (AlgebraicClosure F) hH) where
  toLinearMap := fundamentalGroupMap F (AlgebraicClosure F) G H hG hH f
  isIntertwining' σ := LinearMap.ext <|
    (algebraicFundamentalGroupMap F (AlgebraicClosure F) G H hG hH
      (chosenChoice F G hG) (chosenChoice F H hH) f).2.2.1 σ

/-- Restrict a central Weil parameter along a homomorphism of reductive groups. -/
def pullParameter (f : G ⟶ H) : CentralParameters ρ hH →* CentralParameters ρ hG :=
  cocyclePull (inducedMap hG hH f) ρ

/-- Contravariance, invariance of the coboundary relation and the cocenter
comparison for groups with simply connected derived subgroup. -/
def WeilPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
    (ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (G H : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H),
    (∀ a, pullParameter ρ hG hG (𝟙 G) a = a) ∧
    (∀ a, pullParameter ρ hG hH 0 a = 1) ∧
    (∀ (J : GroupScheme (Spec (CommRingCat.of F))) (hJ : IsConnectedReductive J)
      (f : G ⟶ H) (g : H ⟶ J) a,
      pullParameter ρ hG hJ (f ≫ g) a = pullParameter ρ hG hH f (pullParameter ρ hH hJ g a)) ∧
    (∀ (f : G ⟶ H) a b, SameParameter ρ a b →
      SameParameter ρ (pullParameter ρ hG hH f a) (pullParameter ρ hG hH f b)) ∧
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsDerivedSubgroup i →
      IsSimplyConnected D → ∀ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (hT : IsTorus T.toGrp) (q : G ⟶ T.toGrp),
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
      Function.Bijective (pullParameter ρ hG hT.isConnectedReductive_of_fieldSplitting q) ∧
      ∀ a b, SameParameter ρ (pullParameter ρ hG hT.isConnectedReductive_of_fieldSplitting q a)
          (pullParameter ρ hG hT.isConnectedReductive_of_fieldSplitting q b) → SameParameter ρ a b

end Langlands.Endoscopy.MW

import Langlands.Correspondence.Laumon.RationalPointStalkModel
import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisProof
import Langlands.Correspondence.Laumon.NearbyCyclesReductionProof

/-!
# Continuous finite models of the rational nearby stalks from integral models

Let `K₀` be a complex with `𝒪_L`-coefficients on a chart over `endRing k` and `e` an isomorphism
from its rationalization `ℚ̄_ℓ ⊗ (L ⊗ K₀)` to a complex `K` with `ℚ̄_ℓ`-coefficients. At a point `x`
of the special fibre with maps `τ σ` of the point lifting the Galois action, the rationalization
of nearby stalk cohomology `Hⁿ(Ψ(K₀))_x ⟶ Hⁿ(Ψ(L ⊗ K₀))_x ⟶ Hⁿ(Ψ(K))_x` is semilinear and
equivariant. The comparison with the stalk of the reduction modulo `ℓᵐ` has kernel `ℓᵐ`
times the integral stalk cohomology. If the integral stalk
cohomology is finitely generated, its image spans, the actions at the finite levels are continuous
and the rational action satisfies the laws of an action, then the rational stalk cohomology
satisfies `IsContinuousFiniteModelStalk`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
  {ℓ : ℕ} [Fact ℓ.Prime]

section Generic

variable {Λ₀ Λ₁ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ₀] [IsCommMonObj Λ₀]
  [MonObj Λ₁] [IsCommMonObj Λ₁] (a : Λ₀ ⟶ Λ₁) [IsMonHom a]
  (b : Λ₁ ⟶ Profinite.padicAlgClRingObj.{u} ℓ) [IsMonHom b]

set_option maxRecDepth 20000 in
/-- **Rational nearby stalks from an integral model.** Let `e : ℚ̄_ℓ ⊗ (Λ₁ ⊗ K₀) ≅ K` along
coefficient changes `a`, `b` whose composite sends the global sections of `Λ₀` to constants of norm
at most `1`. At a point `x` of the special fibre with maps `τ σ` lifting the Galois action: if
`Hⁿ(Ψ(K₀))_x` is finitely generated, the image of the change of coefficients spans `Hⁿ(Ψ(K))_x`,
the action on `Hⁿ(Ψ(K₀))_x` is continuous for the `ℓ`-adic topology and the action on `Hⁿ(Ψ(K))_x`
satisfies the laws of an action, then `Hⁿ(Ψ(K))_x` satisfies `IsContinuousFiniteModelStalk`. -/
theorem isContinuousFiniteModelStalk_nearbyStalk_of_model (n : ℤ)
    (hab : ∀ r : MonObj.Γ Λ₀, ∃ c : PadicAlgCl ℓ, ‖c‖ ≤ 1 ∧
      MonObj.Γ.map b (MonObj.Γ.map a r) = Profinite.PadicAlgCl.constRingHom ℓ c)
    (K₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ₀ X)))
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)))
    (e : (L(Mod.extendScalars (coefficientMap b X))).obj
      ((L(Mod.extendScalars (coefficientMap a X))).obj K₀) ≅ K)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (hι : ∀ σ : Gal(endGenericClosure k/endField k), (strictRingGalois σ).comp ι = ι)
    (τ : Gal(endGenericClosure k/endField k) → (F →+* F))
    (hx : ∀ σ, x ≫ strictChartSpecialGalois f σ (hι σ) = Spec.map (CommRingCat.ofHom (τ σ)) ≫ x)
    (hfin : Module.Finite (MonObj.Γ Λ₀) (pointStalkCohomology Λ₀ f (chartNearbyCycles _ ι f K₀) x n))
    (hspan : ∀ v : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f
        (chartNearbyCycles _ ι f K) x n,
      ∃ (t : Finset (pointStalkCohomology Λ₀ f (chartNearbyCycles _ ι f K₀) x n))
        (c : pointStalkCohomology Λ₀ f (chartNearbyCycles _ ι f K₀) x n →
          MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)),
        v = ∑ y ∈ t, c y •
          coefficientChangeStalk b f n
            (nearbyCyclesCoefficientMap (ι := ι) b f ((L(Mod.extendScalars (coefficientMap a X))).obj K₀) ≫
              ((traitNearbyModel ι f).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).map
                (L((strictChartProjection ι f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map e.hom)) x
            (coefficientChangeStalk a f n (nearbyCyclesCoefficientMap (ι := ι) a f K₀) x y))
    (hcont : ∀ (v w : pointStalkCohomology Λ₀ f (chartNearbyCycles _ ι f K₀) x n) (m : ℕ),
      IsOpen {σ : Gal(endGenericClosure k/endField k) | ∃ y,
        ((DerivedCategory.homologyFunctor _ n).map (pointStalkAction Λ₀ f _
            (nearbyCyclesAction _ f K₀) x σ (hι σ) (τ σ) (hx σ))).hom v - w =
          ((ℓ : MonObj.Γ Λ₀) ^ m) • y})
    (hone : pointStalkAction (Profinite.padicAlgClRingObj ℓ) f _ (nearbyCyclesAction _ f K) x
      (1 : Gal(endGenericClosure k/endField k)) (hι 1) (τ 1) (hx 1) = 𝟙 _)
    (hmul : ∀ σ σ', pointStalkAction (Profinite.padicAlgClRingObj ℓ) f _ (nearbyCyclesAction _ f K) x
        (σ * σ') (hι (σ * σ')) (τ (σ * σ')) (hx (σ * σ')) =
      pointStalkAction (Profinite.padicAlgClRingObj ℓ) f _ (nearbyCyclesAction _ f K) x σ'
          (hι σ') (τ σ') (hx σ') ≫
        pointStalkAction (Profinite.padicAlgClRingObj ℓ) f _ (nearbyCyclesAction _ f K) x σ
          (hι σ) (τ σ) (hx σ)) :
    IsContinuousFiniteModelStalk ℓ
      (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f (chartNearbyCycles _ ι f K) x n)
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction (Profinite.padicAlgClRingObj ℓ) f _ (nearbyCyclesAction _ f K) x σ
            (hι σ) (τ σ) (hx σ))) := by
  have hnat₁ := nearbyCyclesCoefficientNaturality _ _ a k A ι X f
  have hnat₂ := nearbyCyclesCoefficientNaturality _ _ b k A ι X f
  have hgal := (nearbyStalkGalois.2 (Profinite.padicAlgClRingObj ℓ) k A ι X f
    ((L(Mod.extendScalars (coefficientMap b X))).obj
      ((L(Mod.extendScalars (coefficientMap a X))).obj K₀))).2.2.2.2.1 K e.hom
  refine isContinuousFiniteModelStalk_of_coefficientChangeStalk a b n hab
    (C₀ := chartNearbyCycles _ ι f K₀)
    (C₁ := chartNearbyCycles _ ι f ((L(Mod.extendScalars (coefficientMap a X))).obj K₀))
    (C := chartNearbyCycles _ ι f K)
    (nearbyCyclesCoefficientMap (ι := ι) a f K₀)
    (nearbyCyclesCoefficientMap (ι := ι) b f ((L(Mod.extendScalars (coefficientMap a X))).obj K₀) ≫
      ((traitNearbyModel ι f).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).map
        (L((strictChartProjection ι f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map e.hom))
    (nearbyCyclesAction _ f K₀) (nearbyCyclesAction _ f _) (nearbyCyclesAction _ f K) x hι τ hx
    (fun σ hσ ↦ hnat₁.2.2.1 K₀ σ hσ)
    (fun σ hσ ↦ Langlands.CategoryTheory.comp_comp_eq_of_comp_eq _ _ _ _ _ _ _
      (hnat₂.2.2.1 _ σ hσ) (hgal σ hσ))
    hfin ?_ hcont hone hmul
  exact hspan

end Generic

section Reduction

variable (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]

set_option maxRecDepth 20000 in
/-- **`ℓ`-adic continuity of the integral nearby stalk.** If the actions on the stalk cohomology of
`Ψ(𝒪_E/ℓᵐ ⊗ K₀)` at `x` have locally constant orbit maps for every `m`, then for all `v w` the set of
`σ` with `σ v - w ∈ ℓᵐ Hⁿ(Ψ(K₀))_x` is open. -/
theorem isOpen_nearbyStalk_integral (n : ℤ)
    (K₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) X)))
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (hι : ∀ σ : Gal(endGenericClosure k/endField k), (strictRingGalois σ).comp ι = ι)
    (τ : Gal(endGenericClosure k/endField k) → (F →+* F))
    (hx : ∀ σ, x ≫ strictChartSpecialGalois f σ (hι σ) = Spec.map (CommRingCat.ofHom (τ σ)) ≫ x)
    (hred : ∀ (m : ℕ) (v w : pointStalkCohomology (Profinite.integersModPowRingObj.{u} ℓ E m) f
        (chartNearbyCycles _ ι f
          ((L(Mod.extendScalars (integersModPowReduction X ℓ E m))).obj K₀)) x n),
      IsOpen {σ : Gal(endGenericClosure k/endField k) |
        ((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction (Profinite.integersModPowRingObj.{u} ℓ E m) f _
            (nearbyCyclesAction _ f ((L(Mod.extendScalars (integersModPowReduction X ℓ E m))).obj K₀))
            x σ (hι σ) (τ σ) (hx σ))).hom v = w})
    (v w : pointStalkCohomology (Profinite.padicIntegersRingObj ℓ E) f
      (chartNearbyCycles _ ι f K₀) x n) (m : ℕ) :
    IsOpen {σ : Gal(endGenericClosure k/endField k) | ∃ y,
      ((DerivedCategory.homologyFunctor _ n).map (pointStalkAction _ f _
          (nearbyCyclesAction _ f K₀) x σ (hι σ) (τ σ) (hx σ))).hom v - w =
        ((ℓ : MonObj.Γ (Profinite.padicIntegersRingObj ℓ E)) ^ m) • y} := by
  have hred_iso := (nearbyCyclesReduction ℓ E k A ι X f).1 m K₀
  have hnatr := nearbyCyclesCoefficientNaturality _ _
    (Profinite.padicIntegersRingObjToIntegersModPow ℓ E m) k A ι X f
  exact isOpen_pointStalk_congruence_of_isIso_reduction E m n
    (nearbyCyclesCoefficientMap (ι := ι) (Profinite.padicIntegersRingObjToIntegersModPow ℓ E m) f K₀)
    (nearbyCyclesAction _ f K₀) (nearbyCyclesAction _ f _) x hι τ hx
    (fun σ hσ ↦ hnatr.2.2.1 K₀ σ hσ) (hred m) v w

end Reduction

end Langlands.Henniart.Laumon

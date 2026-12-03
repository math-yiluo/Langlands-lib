import Langlands.Correspondence.Laumon.ContinuousFiniteModelCriterion
import Langlands.Correspondence.Laumon.PointStalkReductionKernel
import Langlands.Correspondence.Laumon.Completion

/-!
# Continuous finite models of rational stalks from integral models

Let `C₀` be a complex with `𝒪_L`-coefficients on the special fibre of a strict chart, and `C` a
complex with `ℚ̄_ℓ`-coefficients identified with its rationalization in two steps
`c₁ : L ⊗ C₀ ⟶ C₁`, `c₂ : ℚ̄_ℓ ⊗ C₁ ⟶ C`, compatibly with maps `act` giving the Galois actions on
the stalks at the lift of a rational point. If the integral stalk cohomology is finitely
generated, its image spans the rational stalk cohomology, and the integral action is continuous
for the `ℓ`-adic topology, then the rational stalk cohomology is a continuous `ℓ`-adic
representation defined over a finite extension of `ℚ_ℓ`.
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
  {Λ₀ Λ₁ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ₀] [IsCommMonObj Λ₀]
  [MonObj Λ₁] [IsCommMonObj Λ₁] (a : Λ₀ ⟶ Λ₁) [IsMonHom a]
  (b : Λ₁ ⟶ Profinite.padicAlgClRingObj.{u} ℓ) [IsMonHom b]

/-- The image of the two-step change of coefficients `Hⁿ(C₀)_x ⟶ Hⁿ(C₁)_x ⟶ Hⁿ(C)_x` spans the
stalk cohomology of `C` over the global sections of `ℚ̲̄_ℓ`: every element is a finite linear
combination of images. -/
def CoefficientChangeStalkSpans (n : ℤ)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ₀ (strictChartSpecial ι f)))}
    {C₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ₁ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι f)))}
    (c₁ : (Mod.extendScalars (coefficientMap a
      (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶ C₁)
    (c₂ : (Mod.extendScalars (coefficientMap b
      (strictChartSpecial ι f))).leftDerivedFunctor.obj C₁ ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f) :
    Prop :=
  ∀ v : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f C x n,
    ∃ (t : Finset (pointStalkCohomology Λ₀ f C₀ x n))
      (c : pointStalkCohomology Λ₀ f C₀ x n → MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)),
      v = ∑ y ∈ t, c y • coefficientChangeStalk b f n c₂ x (coefficientChangeStalk a f n c₁ x y)

set_option maxHeartbeats 400000 in
/-- **Continuous finite models from integral models.** Let `C₀`, `C₁`, `C` be complexes with
coefficients `Λ₀`, `Λ₁` and `ℚ̄_ℓ` on the special fibre, with maps `act₀`, `act₁`, `act`, and let
`c₁ : Λ₁ ⊗ C₀ ⟶ C₁` and `c₂ : ℚ̄_ℓ ⊗ C₁ ⟶ C` be compatible with these maps along coefficient changes
`a`, `b` whose composite sends the global sections of `Λ₀` to constants of norm at most `1`. Let
`x` be a point of the special fibre with maps `τ σ` of the point lifting the action of `σ`. If the
stalk cohomology of `C₀` at `x` is finitely generated, its image spans the stalk cohomology of `C`,
the action on it is continuous for the `ℓ`-adic topology and the action on the stalk cohomology
of `C` satisfies the laws of an action, then the stalk cohomology of `C` satisfies
`IsContinuousFiniteModelStalk`. -/
theorem isContinuousFiniteModelStalk_of_coefficientChangeStalk (n : ℤ)
    (hab : ∀ r : MonObj.Γ Λ₀, ∃ c : PadicAlgCl ℓ, ‖c‖ ≤ 1 ∧
      MonObj.Γ.map b (MonObj.Γ.map a r) = Profinite.PadicAlgCl.constRingHom ℓ c)
    {C₀ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ₀ (strictChartSpecial ι f)))}
    {C₁ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ₁ (strictChartSpecial ι f)))}
    {C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι f)))}
    (c₁ : (Mod.extendScalars (coefficientMap a
      (strictChartSpecial ι f))).leftDerivedFunctor.obj C₀ ⟶ C₁)
    (c₂ : (Mod.extendScalars (coefficientMap b
      (strictChartSpecial ι f))).leftDerivedFunctor.obj C₁ ⟶ C)
    (act₀ : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ₀⟧).obj C₀ ⟶ C₀)
    (act₁ : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ₁⟧).obj C₁ ⟶ C₁)
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (hι : ∀ σ : Gal(endGenericClosure k/endField k), (strictRingGalois σ).comp ι = ι)
    (τ : Gal(endGenericClosure k/endField k) → (F →+* F))
    (hx : ∀ σ, x ≫ strictChartSpecialGalois f σ (hι σ) =
      Spec.map (CommRingCat.ofHom (τ σ)) ≫ x)
    (hact₁ : ∀ σ hσ, (Mod.extendScalars (coefficientMap a
        (strictChartSpecial ι f))).leftDerivedFunctor.map (act₀ σ hσ) ≫ c₁ =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app C₀ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ₁⟧).map c₁ ≫ act₁ σ hσ)
    (hact₂ : ∀ σ hσ, (Mod.extendScalars (coefficientMap b
        (strictChartSpecial ι f))).leftDerivedFunctor.map (act₁ σ hσ) ≫ c₂ =
      (derivedUpperStarExtendScalarsIso b (strictChartSpecialGalois f σ hσ)).hom.app C₁ ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).map c₂ ≫ act σ hσ)
    (hfin : Module.Finite (MonObj.Γ Λ₀) (pointStalkCohomology Λ₀ f C₀ x n))
    (hspan : ∀ v : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f C x n,
      ∃ (t : Finset (pointStalkCohomology Λ₀ f C₀ x n))
        (c : pointStalkCohomology Λ₀ f C₀ x n → MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)),
        v = ∑ y ∈ t, c y • coefficientChangeStalk b f n c₂ x (coefficientChangeStalk a f n c₁ x y))
    (hcont : ∀ (v w : pointStalkCohomology Λ₀ f C₀ x n) (m : ℕ),
      IsOpen {σ : Gal(endGenericClosure k/endField k) | ∃ y,
        ((DerivedCategory.homologyFunctor _ n).map (pointStalkAction Λ₀ f C₀ act₀ x σ
            (hι σ) (τ σ) (hx σ))).hom v - w =
          ((ℓ : MonObj.Γ Λ₀) ^ m) • y})
    (hone : pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x
      (1 : Gal(endGenericClosure k/endField k))
      (hι 1)
      (τ 1) (hx 1) = 𝟙 _)
    (hmul : ∀ σ σ', pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x (σ * σ')
        (hι (σ * σ')) (τ (σ * σ')) (hx (σ * σ')) =
      pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x σ'
          (hι σ') (τ σ') (hx σ') ≫
        pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x σ
          (hι σ) (τ σ) (hx σ)) :
    IsContinuousFiniteModelStalk ℓ (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f C x n)
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x σ
            (hι σ) (τ σ) (hx σ))) := by
  have := hfin
  refine isContinuousFiniteModelStalk_of_semilinear_comp
    (pointStalkCohomology Λ₀ f C₀ x n) (pointStalkCohomology Λ₁ f C₁ x n)
    (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) f C x n)
    (MonObj.Γ.map a) (MonObj.Γ.map b) hab
    (coefficientChangeStalk a f n c₁ x) (coefficientChangeStalk b f n c₂ x)
    (coefficientChangeStalk_smul a f n c₁ x) (coefficientChangeStalk_smul b f n c₂ x) hspan
    (fun σ ↦ (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction Λ₀ f C₀ act₀ x σ (hι σ) (τ σ) (hx σ)))
    (fun σ ↦ (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction Λ₁ f C₁ act₁ x σ (hι σ) (τ σ) (hx σ)))
    (fun σ ↦ (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction (Profinite.padicAlgClRingObj ℓ) f C act x σ
        (hι σ) (τ σ) (hx σ)))
    ?_ ?_ ?_ ?_ ?_
  · intro σ y
    exact coefficientChangeStalk_pointStalkAction a f n c₁ act₀ act₁ x σ
      (hι σ) (τ σ) (hx σ) (hact₁ σ _) y
  · intro σ y
    exact coefficientChangeStalk_pointStalkAction b f n c₂ act₁ act x σ
      (hι σ) (τ σ) (hx σ) (hact₂ σ _) y
  · exact hcont
  · exact (congrArg (DerivedCategory.homologyFunctor _ n).map hone).trans
      (CategoryTheory.Functor.map_id _ _)
  · intro σ σ'
    exact (congrArg (DerivedCategory.homologyFunctor _ n).map (hmul σ σ')).trans
      (CategoryTheory.Functor.map_comp _ _ _)

section Reduction

variable (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)] (m : ℕ)

set_option quotPrecheck false in
local notation "Λ" => Profinite.padicIntegersRingObj ℓ E
set_option quotPrecheck false in
local notation "Λ'" => Profinite.integersModPowRingObj ℓ E m
set_option quotPrecheck false in
local notation "red" => Profinite.padicIntegersRingObjToIntegersModPow ℓ E m
set_option quotPrecheck false in
local notation "Y" => strictChartSpecial ι f
set_option quotPrecheck false in
local notation "G" => Gal(endGenericClosure k/endField k)

set_option maxHeartbeats 600000 in
/-- The reduction comparison at exponent `m` transfers openness of the orbit fibres to
openness of the congruence classes modulo `ℓᵐ` on the integral stalk. -/
theorem isOpen_pointStalk_congruence_of_isIso_reduction (n : ℤ)
    {C₀ : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))}
    {C : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ' Y))}
    (c : (L(Mod.extendScalars (coefficientMap red Y))).obj C₀ ⟶ C) [IsIso c]
    (act₀ : ∀ (σ : G) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C₀ ⟶ C₀)
    (act : ∀ (σ : G) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ Y)
    (hι : ∀ σ : G, (strictRingGalois σ).comp ι = ι) (τ : G → (F →+* F))
    (hx : ∀ σ, x ≫ strictChartSpecialGalois f σ (hι σ) = Spec.map (CommRingCat.ofHom (τ σ)) ≫ x)
    (hact : ∀ (σ : G) (hσ : (strictRingGalois σ).comp ι = ι),
      (L(Mod.extendScalars (coefficientMap red Y))).map (act₀ σ hσ) ≫ c =
        (derivedUpperStarExtendScalarsIso red (strictChartSpecialGalois f σ hσ)).hom.app C₀ ≫
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map c ≫ act σ hσ)
    (hred : IsDiscreteContinuousAction (fun σ : G => (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction Λ' f C act x σ (hι σ) (τ σ) (hx σ))))
    (v w : pointStalkCohomology Λ f C₀ x n) :
    IsOpen {σ : G | ∃ y,
      ((DerivedCategory.homologyFunctor _ n).map
        (pointStalkAction Λ f C₀ act₀ x σ (hι σ) (τ σ) (hx σ))).hom v - w =
          ((ℓ : MonObj.Γ Λ) ^ m) • y} :=
  isOpen_setOf_exists_eq_pow_smul_of_kernel (coefficientChangeStalk red f n c x)
    (fun σ ↦ (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction Λ f C₀ act₀ x σ (hι σ) (τ σ) (hx σ)))
    (fun σ ↦ (DerivedCategory.homologyFunctor _ n).map
      (pointStalkAction Λ' f C act x σ (hι σ) (τ σ) (hx σ)))
    (fun σ y ↦ coefficientChangeStalk_pointStalkAction red f n c act₀ act x σ
      (hι σ) (τ σ) (hx σ) (hact σ _) y) m
    (fun y ↦ coefficientChangeStalk_integersModPow_eq_zero_iff f n c x y) hred v w

end Reduction

end Langlands.Henniart.Laumon

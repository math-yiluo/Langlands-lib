import Langlands.Correspondence.Laumon.LocalFourierKernelConstantExtension
import Langlands.Correspondence.Laumon.EndConstantExtensionNearby
import Langlands.Correspondence.Laumon.LocalTameFourierReduction
import Langlands.Correspondence.Laumon.LocalFourierNearby
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkComparison
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleProof
import WeilConjectures.Tactic.TransportExact

/-!
# Local Fourier stalks under an extension of the constants

For finite fields `k ⊆ k₁` and an isomorphism `e : Lg^* K_ψ(C) ≅ K_ψ₁(C₁)` of local Fourier
kernels along the map `g = localFourierProductExtension k k₁` of products of end traits, the
degree-one local Fourier stalks of `C` and `C₁` are isomorphic (`localFourierStalkExtensionIso`).
The isomorphism is the composite of the inverse of the nearby comparison over `k`
(`localFourierNearbyComparisonIso`), the map of degree-one stalks at the lifted closed pairs
induced by `nearbyExtensionMap` (`localFourierNearbyStalkExtension`), and the nearby comparison
over `k₁`. It intertwines the action of `endConstantExtensionRes k k₁ σ₁` for any local Fourier
system over `k` with the action of `σ₁` for any local Fourier system over `k₁`
(`localFourierStalkExtensionIso_equivariant`). With the kernel comparison
`nonempty_localFourierKernel_extension` for the character `ψ ∘ Tr_{k₁/k}`, this gives
`exists_localFourierStalk_constantExtension`, the stalk assertion of Laumon (1987), (2.5.2).
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Abstract

/-- A morphism of modules with bijective underlying map, as an isomorphism. -/
def isoOfBijectiveHom {R : Type*} [Ring R] {M N : ModuleCat.{v} R} (n : M ⟶ N)
    (hn : Function.Bijective n.hom) : M ≅ N :=
  (LinearEquiv.ofBijective n.hom hn).toModuleIso

/-- The underlying morphism of `isoOfBijectiveHom n hn` is `n`. -/
theorem isoOfBijectiveHom_hom {R : Type*} [Ring R] {M N : ModuleCat.{v} R} (n : M ⟶ N)
    (hn : Function.Bijective n.hom) : (isoOfBijectiveHom n hn).hom = n :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Two composites of morphisms of modules agree when they agree on every element. -/
theorem comp_eq_comp_of_hom_apply {R : Type*} [Ring R] {A B C D : ModuleCat.{v} R}
    (a : A ⟶ B) (n : B ⟶ D) (m : A ⟶ C) (b : C ⟶ D)
    (h : ∀ y, n.hom (a.hom y) = b.hom (m.hom y)) : a ≫ n = m ≫ b :=
  ModuleCat.hom_ext (LinearMap.ext h)

/-- An intertwining relation `a' ≫ n' = n' ≫ b'` transfers along equalities of objects to
heterogeneously equal morphisms `a`, `n`, `b`. -/
theorem comp_eq_comp_of_heq {C : Type*} [Category C] {X X' Y Y' : C} (hX : X = X')
    (hY : Y = Y') (a : X ⟶ X) (a' : X' ⟶ X') (n : X ⟶ Y) (n' : X' ⟶ Y') (b : Y ⟶ Y)
    (b' : Y' ⟶ Y') (ha : HEq a a') (hn : HEq n n') (hb : HEq b b') (h : a' ≫ n' = n' ≫ b') :
    a ≫ n = n ≫ b := by
  subst hX hY
  rw [eq_of_heq ha, eq_of_heq hn, eq_of_heq hb]
  exact h

/-- Conjugating an intertwining isomorphism by two intertwining isomorphisms gives an
intertwining isomorphism. -/
theorem conj_trans_hom_comm {C : Type*} [Category C] {A A' B B' : C} (c : A ≅ A')
    (c₁ : B ≅ B') (E : A ≅ B) (n : A ⟶ B) (hE : E.hom = n) (a : A ⟶ A) (a' : A' ⟶ A')
    (b : B ⟶ B) (b' : B' ⟶ B')
    (ha : a ≫ c.hom = c.hom ≫ a') (hb : b ≫ c₁.hom = c₁.hom ≫ b') (hn : a ≫ n = n ≫ b) :
    a' ≫ (c.symm ≪≫ E ≪≫ c₁).hom = (c.symm ≪≫ E ≪≫ c₁).hom ≫ b' := by
  have ha' : a' = c.inv ≫ a ≫ c.hom := by rw [ha, Iso.inv_hom_id_assoc]
  rw [ha', Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, hE]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hn, hb]

end Abstract

section Rational

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁]
  {X X₁ : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))} {f₁ : X₁ ⟶ Spec (.of (endRing k₁))}
  (g : X₁ ⟶ X) (hg : g ≫ f = f₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
  {B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X))}
  {B₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
    (condensedRingObj Λ X₁))}
  (e : L((g)^*⟦Λ⟧).obj B ⟶ B₁)
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
  (x₀₁ : Spec (.of k₁) ⟶ X₁) (hx₀₁ : x₀₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (endResidue k₁)))
  (hx : x₀₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k k₁)) ≫ x₀)

/-- The map of degree-`n` stalks of nearby cycles at the lifts of the rational points `x₀`,
`x₀₁` induced by `e : Lg^* B ⟶ B₁`. -/
def rationalNearbyStalkExtension (n : ℤ) :
    pointStalkCohomology Λ (ι := endStrictRingHom k) f
        (chartNearbyCycles Λ (endStrictRingHom k) f B)
        (rationalStrictChartPoint (f := f) x₀ hx₀) n ⟶
      pointStalkCohomology Λ (ι := endStrictRingHom k₁) f₁
        (chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁)
        (rationalStrictChartPoint (f := f₁) x₀₁ hx₀₁) n :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
    (pointStalkPullback Λ (ι := endStrictRingHom k) (ι₁ := endStrictRingHom k₁)
      (strictChartSpecialExtensionMap g hg) (nearbyExtensionMap Λ g hg e)
      (rationalStrictChartPoint (f := f) x₀ hx₀) (rationalStrictChartPoint (f := f₁) x₀₁ hx₀₁)
      (Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)))
      (rationalStrictChartPoint_extension g hg x₀ hx₀ x₀₁ hx₀₁ hx))

/-- If the map of strict charts and `e` are isomorphisms, the map of rational nearby stalks is
bijective. -/
theorem bijective_rationalNearbyStalkExtension [Finite k] [Finite k₁]
    [IsIso (strictChartExtensionMap g hg)] [IsIso e] (n : ℤ) :
    Function.Bijective (rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n).hom := by
  have : IsIso (nearbyExtensionMap Λ g hg e) := isIso_nearbyExtensionMap Λ g hg e
  exact bijective_homology_pointStalkPullback Λ _ _ _ _ _ _ n

/-- The map of rational nearby stalks intertwines the action of `σ` over `k` with that of `σ₁`
over `k₁` when `endClosureMap k k₁` intertwines `σ` and `σ₁`. -/
theorem rationalNearbyStalkExtension_action (σ : Gal(endGenericClosure k/endField k))
    (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k) f B)
          (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) x₀ hx₀ σ) ≫
        rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n =
      rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁)
            (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁) x₀₁ hx₀₁ σ₁) :=
  comp_eq_comp_of_hom_apply
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k) f B)
          (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) x₀ hx₀ σ))
    (rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
    (rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
      (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁)
        (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁) x₀₁ hx₀₁ σ₁))
    (fun y => nearbyExtension_pointStalkAction Λ g hg σ σ₁ h
      (strictRingGalois_comp_endStrictRingHom σ) (strictRingGalois_comp_endStrictRingHom σ₁) e
      (rationalStrictChartPoint (f := f) x₀ hx₀) (rationalStrictChartPoint (f := f₁) x₀₁ hx₀₁)
      (Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)))
      (rationalStrictChartPoint_extension g hg x₀ hx₀ x₀₁ hx₀₁ hx)
      (strictResidueGalois (k := k) σ) (strictResidueGalois (k := k₁) σ₁)
      (rationalStrictChartPoint_galois x₀ hx₀ σ) (rationalStrictChartPoint_galois x₀₁ hx₀₁ σ₁)
      (strictResidueGalois_extension σ σ₁ h) n y)

/-- `rationalNearbyStalkExtension` on the second vertices of the specialization triangles, which
carry the nearby cycles. -/
abbrev rationalTriangleStalkExtension (n : ℤ) :
    pointStalkCohomology Λ (ι := endStrictRingHom k) f
        (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
        (rationalStrictChartPoint (f := f) x₀ hx₀) n ⟶
      pointStalkCohomology Λ (ι := endStrictRingHom k₁) f₁
        (chartVanishingTriangle Λ f₁ (strictChartPullback Λ (endStrictRingHom k₁) f₁ B₁)).obj₂
        (rationalStrictChartPoint (f := f₁) x₀₁ hx₀₁) n :=
  rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n

/-- The degree-`n` stalk of the second vertex of the specialization triangle is the stalk of the
nearby cycles. -/
theorem triangleNearbyStalk_eq (n : ℤ) :
    pointStalkCohomology Λ (ι := endStrictRingHom k) f
        (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
        (rationalStrictChartPoint (f := f) x₀ hx₀) n =
      pointStalkCohomology Λ (ι := endStrictRingHom k) f
        (chartNearbyCycles Λ (endStrictRingHom k) f B)
        (rationalStrictChartPoint (f := f) x₀ hx₀) n :=
  rfl

/-- The cohomology of `rationalPointStalkAction` depends only on the complex and on the values
of the action maps. -/
theorem homology_rationalPointStalkAction_heq (C C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))) (hC : C = C')
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    (act' : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    (h : ∀ σ hσ, HEq (act σ hσ) (act' σ hσ)) (σ : Gal(endGenericClosure k/endField k)) (n : ℤ) :
    HEq ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ C act x₀ hx₀ σ))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ C' act' x₀ hx₀ σ)) := by
  subst hC
  obtain rfl : act = act' := funext fun σ => funext fun hσ => eq_of_heq (h σ hσ)
  rfl

/-- The canonical action on the stalk of the second vertex of the specialization triangle is
the action on the stalk of the nearby cycles. -/
theorem triangleNearbyStalkAction_heq (σ : Gal(endGenericClosure k/endField k)) (n : ℤ) :
    HEq ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ
          (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
          (nearbyCyclesTriangleAction Λ f B) x₀ hx₀ σ))
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k) f B)
          (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) x₀ hx₀ σ)) :=
  homology_rationalPointStalkAction_heq Λ x₀ hx₀
    (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
    (chartNearbyCycles Λ (endStrictRingHom k) f B) rfl (nearbyCyclesTriangleAction Λ f B)
    (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) (fun _ _ => HEq.rfl) σ n

/-- `rationalTriangleStalkExtension` is `rationalNearbyStalkExtension` with its source and target
written on the specialization triangles. -/
theorem rationalTriangleStalkExtension_heq (n : ℤ) :
    HEq (rationalTriangleStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
      (rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n) :=
  HEq.rfl

/-- `rationalNearbyStalkExtension_action` for the canonical actions on the second vertices of
the specialization triangles. -/
theorem rationalTriangleStalkExtension_action (σ : Gal(endGenericClosure k/endField k))
    (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x)) (n : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (rationalPointStalkAction Λ
          (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
          (nearbyCyclesTriangleAction Λ f B) x₀ hx₀ σ) ≫
        rationalTriangleStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n =
      rationalTriangleStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          (rationalPointStalkAction Λ
            (chartVanishingTriangle Λ f₁
              (strictChartPullback Λ (endStrictRingHom k₁) f₁ B₁)).obj₂
            (nearbyCyclesTriangleAction Λ f₁ B₁) x₀₁ hx₀₁ σ₁) :=
  comp_eq_comp_of_heq (triangleNearbyStalk_eq Λ (B := B) x₀ hx₀ n)
    (triangleNearbyStalk_eq Λ (B := B₁) x₀₁ hx₀₁ n)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
      (rationalPointStalkAction Λ
        (chartVanishingTriangle Λ f (strictChartPullback Λ (endStrictRingHom k) f B)).obj₂
        (nearbyCyclesTriangleAction Λ f B) x₀ hx₀ σ))
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
      (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k) f B)
        (nearbyCyclesAction (ι := endStrictRingHom k) Λ f B) x₀ hx₀ σ))
    (rationalTriangleStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
    (rationalNearbyStalkExtension Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
      (rationalPointStalkAction Λ
        (chartVanishingTriangle Λ f₁ (strictChartPullback Λ (endStrictRingHom k₁) f₁ B₁)).obj₂
        (nearbyCyclesTriangleAction Λ f₁ B₁) x₀₁ hx₀₁ σ₁))
    ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
      (rationalPointStalkAction Λ (chartNearbyCycles Λ (endStrictRingHom k₁) f₁ B₁)
        (nearbyCyclesAction (ι := endStrictRingHom k₁) Λ f₁ B₁) x₀₁ hx₀₁ σ₁))
    (triangleNearbyStalkAction_heq Λ (B := B) x₀ hx₀ σ n)
    (rationalTriangleStalkExtension_heq Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx n)
    (triangleNearbyStalkAction_heq Λ (B := B₁) x₀₁ hx₀₁ σ₁ n)
    (rationalNearbyStalkExtension_action Λ g hg e x₀ hx₀ x₀₁ hx₀₁ hx σ σ₁ h n)

end Rational

section Stalk

variable (k k₁ : Type u) [Field k] [Fintype k] [Field k₁] [Fintype k₁] [Algebra k k₁]

/-- The map of strict charts of the local Fourier products is an isomorphism. -/
instance isIso_localFourierStrictChartExtensionMap :
    IsIso (strictChartExtensionMap (localFourierProductExtension k k₁)
      (localFourierProductExtension_chart k k₁)) :=
  isIso_strictChartExtensionMap (isPullback_localFourierProductExtension k k₁)

variable {k k₁} (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k₁ ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (ψ₁ : AddChar k₁ (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The map of degree-one nearby stalks of local Fourier kernels at the closed pairs induced by
a morphism `e : Lg^* K_ψ(C) ⟶ K_ψ₁(C₁)` along the map of products. -/
abbrev localFourierNearbyStalkExtension {C : DΛ[puncturedEnd k .zero]}
    {C₁ : DΛ[puncturedEnd k₁ .zero]}
    (e : L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C) ⟶
      (localFourierKernel ℓ ψ₁ φ).obj C₁) :
    localFourierNearbyStalk ℓ ψ φ C ⟶ localFourierNearbyStalk ℓ ψ₁ φ C₁ :=
  rationalTriangleStalkExtension Λ (localFourierProductExtension k k₁)
    (localFourierProductExtension_chart k k₁) e (localFourierClosedPoint k)
    (localFourierClosedPoint_chart k) (localFourierClosedPoint k₁)
    (localFourierClosedPoint_chart k₁) (localFourierClosedPoint_extension k k₁) 1

/-- The map of degree-one nearby stalks induced by an isomorphism of kernels is bijective. -/
theorem bijective_localFourierNearbyStalkExtension {C : DΛ[puncturedEnd k .zero]}
    {C₁ : DΛ[puncturedEnd k₁ .zero]}
    (e : L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C) ≅
      (localFourierKernel ℓ ψ₁ φ).obj C₁) :
    Function.Bijective (localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e.hom).hom :=
  bijective_rationalNearbyStalkExtension Λ (localFourierProductExtension k k₁)
    (localFourierProductExtension_chart k k₁) e.hom (localFourierClosedPoint k)
    (localFourierClosedPoint_chart k) (localFourierClosedPoint k₁)
    (localFourierClosedPoint_chart k₁) (localFourierClosedPoint_extension k k₁) 1

/-- The map of degree-one nearby stalks intertwines the canonical nearby action of
`endConstantExtensionRes k k₁ σ₁` over `k` with that of `σ₁` over `k₁`. -/
theorem localFourierNearbyStalkExtension_action {C : DΛ[puncturedEnd k .zero]}
    {C₁ : DΛ[puncturedEnd k₁ .zero]}
    (e : L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C) ⟶
      (localFourierKernel ℓ ψ₁ φ).obj C₁)
    (σ₁ : Gal(endGenericClosure k₁/endField k₁)) :
    localFourierNearbyStalkAction ℓ ψ φ C (endConstantExtensionRes k k₁ σ₁) ≫
        localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e =
      localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e ≫ localFourierNearbyStalkAction ℓ ψ₁ φ C₁ σ₁ :=
  rationalTriangleStalkExtension_action Λ (localFourierProductExtension k k₁)
    (localFourierProductExtension_chart k k₁) e (localFourierClosedPoint k)
    (localFourierClosedPoint_chart k) (localFourierClosedPoint k₁)
    (localFourierClosedPoint_chart k₁) (localFourierClosedPoint_extension k k₁)
    (endConstantExtensionRes k k₁ σ₁) σ₁ (endClosureMap_endConstantExtensionRes k k₁ σ₁) 1

/-- The isomorphism of degree-one local Fourier stalks induced by an isomorphism
`e : Lg^* K_ψ(C) ≅ K_ψ₁(C₁)` of local Fourier kernels along the map of products: the inverse
of the nearby comparison over `k`, the map of nearby stalks, and the nearby comparison over
`k₁`. -/
def localFourierStalkExtensionIso {C : DΛ[puncturedEnd k .zero]}
    {C₁ : DΛ[puncturedEnd k₁ .zero]}
    (e : L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C) ≅
      (localFourierKernel ℓ ψ₁ φ).obj C₁) :
    localFourierStalk ℓ ψ φ C ≅ localFourierStalk ℓ ψ₁ φ C₁ :=
  (localFourierNearbyComparisonIso ℓ ψ φ C).symm ≪≫
    isoOfBijectiveHom (localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e.hom)
      (bijective_localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e) ≪≫
    localFourierNearbyComparisonIso ℓ ψ₁ φ C₁

/-- The isomorphism of stalks intertwines the action of `endConstantExtensionRes k k₁ σ₁`
for any local Fourier system over `k` with the action of `σ₁` for any local Fourier system over
`k₁`. -/
theorem localFourierStalkExtensionIso_equivariant {C : DΛ[puncturedEnd k .zero]}
    {C₁ : DΛ[puncturedEnd k₁ .zero]}
    (e : L((localFourierProductExtension k k₁)^*⟦Λ⟧).obj ((localFourierKernel ℓ ψ φ).obj C) ≅
      (localFourierKernel ℓ ψ₁ φ).obj C₁)
    (S : LocalFourierSystem k) (S₁ : LocalFourierSystem k₁)
    (σ₁ : Gal(endGenericClosure k₁/endField k₁)) :
    localFourierStalkAction ℓ ψ φ S C (endConstantExtensionRes k k₁ σ₁) ≫
        (localFourierStalkExtensionIso ℓ ψ ψ₁ φ e).hom =
      (localFourierStalkExtensionIso ℓ ψ ψ₁ φ e).hom ≫ localFourierStalkAction ℓ ψ₁ φ S₁ C₁ σ₁ :=
  conj_trans_hom_comm (localFourierNearbyComparisonIso ℓ ψ φ C)
    (localFourierNearbyComparisonIso ℓ ψ₁ φ C₁)
    (isoOfBijectiveHom (localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e.hom)
      (bijective_localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e))
    (localFourierNearbyStalkExtension ℓ ψ ψ₁ φ e.hom)
    (isoOfBijectiveHom_hom _ _)
    (localFourierNearbyStalkAction ℓ ψ φ C (endConstantExtensionRes k k₁ σ₁))
    (localFourierStalkAction ℓ ψ φ S C (endConstantExtensionRes k k₁ σ₁))
    (localFourierNearbyStalkAction ℓ ψ₁ φ C₁ σ₁)
    (localFourierStalkAction ℓ ψ₁ φ S₁ C₁ σ₁)
    (localFourierNearbyComparisonIso_equivariant ℓ ψ φ C S (endConstantExtensionRes k k₁ σ₁))
    (localFourierNearbyComparisonIso_equivariant ℓ ψ₁ φ C₁ S₁ σ₁)
    (localFourierNearbyStalkExtension_action ℓ ψ ψ₁ φ e.hom σ₁)

/-- **Local Fourier stalks under an extension of the constants.** For every local Fourier
system over `k` there is one over `k₁` such that the degree-one stalk over `k₁` of the input
pulled back to `k₁`, for the character `ψ ∘ Tr_{k₁/k}`, is equivariantly isomorphic to the stalk
over `k`, with the action restricted along `endConstantExtensionRes k k₁`. -/
theorem exists_localFourierStalk_constantExtension (S : LocalFourierSystem k)
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)) :
    ∃ S₁ : LocalFourierSystem k₁, IsEquivariantlyIsomorphic
      (fun τ => localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)
        (endConstantExtensionRes k k₁ τ))
      (localFourierStalkAction ℓ (traceCharacter k ψ k₁) φ S₁
        (localFourierInput ℓ (endLisseConstantExtension k k₁ ℓ V))) := by
  obtain ⟨S₁, hS₁⟩ := (vanishingCyclesTriangle k₁ (endRing k₁) (endStrictRingHom k₁)
    (localFourierProduct k₁) (localFourierChart k₁)).2
  obtain ⟨e⟩ := nonempty_localFourierKernel_extension k k₁ ℓ ψ φ (localFourierInput ℓ V)
    (localFourierInput ℓ (endLisseConstantExtension k k₁ ℓ V))
    (leftDerivedUpperStarLisseComplexIso ℓ (Spec.map (CommRingCat.ofHom (endFieldMap k k₁))) V)
  exact ⟨⟨S₁, hS₁⟩, localFourierStalkExtensionIso ℓ ψ (traceCharacter k ψ k₁) φ e,
    localFourierStalkExtensionIso_equivariant ℓ ψ (traceCharacter k ψ k₁) φ e S ⟨S₁, hS₁⟩⟩

end Stalk

end Langlands.Henniart.Laumon

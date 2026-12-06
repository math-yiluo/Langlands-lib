import Langlands.Correspondence.Laumon.InfiniteFourierFieldSectionsHom

/-!
# Additivity and scalars of the identifications at `∞'`

The maps of morphisms `Lπ^*(Λ[-n]) ⟶ P` used for the generic monodromy at `∞'` of a Fourier
transform are additive and commute with the precomposition by the pullback of an endomorphism
of `Λ[-n]`. These maps are: for a general chart, `genericToNearbyHom`, from morphisms on the
geometric generic fibre to morphisms into the nearby cycles on the special fibre, and its
version `genericToNearbyStalkHom` at one point of the special fibre; and, for the identity
chart, `genericToStrictGenericHom` to the strict generic point and `strictGenericToFourierHom`
to the Fourier transform. For a general chart `genericToNearbyStalkHom` need not be bijective
(on two disjoint copies of a trait it projects onto one summand); it is bijective for the
identity chart over a finite field (`bijective_genericToNearbyStalkHom`). Through
`pointSectionsHomEquiv`,
`genericToNearbyStalkHom` carries the action on the geometric generic fibre to the stalk action
(`pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action`), and precomposition with the
multiplication by `a ∈ Γ Λ` to the multiplication by `a`
(`pointSectionsHomEquiv_symm_precomp`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))


section Lift

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

variable {Y Y' : Scheme.{u}}

theorem schemeSectionsCounit_add (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (v v' : schemeSectionsUnit Λ Y n ⟶ R((j)_*⟦Λ⟧).obj P) :
    schemeSectionsCounit Λ j n (v + v') =
      schemeSectionsCounit Λ j n v + schemeSectionsCounit Λ j n v' := by
  rw [schemeSectionsCounit, schemeSectionsCounit, schemeSectionsCounit,
    schemeSectionsRestrict_add, Preadditive.add_comp]

theorem schemeSectionsLift_add (j : Y' ⟶ Y) (n : ℤ) {P : DΛ[Λ, Y']}
    (w w' : schemeSectionsUnit Λ Y' n ⟶ P) :
    schemeSectionsLift Λ j n (w + w') = schemeSectionsLift Λ j n w + schemeSectionsLift Λ j n w' := by
  apply schemeSectionsCounit_injective Λ j n
  rw [schemeSectionsCounit_add, schemeSectionsCounit_lift, schemeSectionsCounit_lift,
    schemeSectionsCounit_lift]

end Lift

section Nearby

variable {k : Type u} [Field k]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) (B : DΛ[Λ, X])

/-- `genericToNearbyHom` is additive. -/
theorem genericToNearbyHom_add (n : ℤ)
    (w w' : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyHom Λ f B n (w + w') =
      genericToNearbyHom Λ f B n w + genericToNearbyHom Λ f B n w' := by
  have h := (congrArg (schemeSectionsRestrict Λ (traitNearbyModel ι f).i n)
    (schemeSectionsLift_add Λ (traitNearbyModel ι f).j n w w')).trans
    (schemeSectionsRestrict_add Λ (traitNearbyModel ι f).i n _ _)
  delta genericToNearbyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

/-- `genericToNearbyHom` commutes with precomposition by the pullback of an endomorphism of
`Λ[-n]`. -/
theorem genericToNearbyHom_precomp (n : ℤ) (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyHom Λ f B n (L((toSpecZ (traitNearbyModel ι f).generic)^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ (strictChartSpecial ι f))^*⟦Λ⟧).map m ≫ genericToNearbyHom Λ f B n w := by
  have h := (congrArg (schemeSectionsRestrict Λ (traitNearbyModel ι f).i n)
    (schemeSectionsLift_precomp Λ (traitNearbyModel ι f).j n m w)).trans
    (schemeSectionsRestrict_precomp Λ (traitNearbyModel ι f).i n m _)
  delta genericToNearbyHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

/-- `genericToNearbyStalkHom` is additive. -/
theorem genericToNearbyStalkHom_add {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (w w' : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyStalkHom Λ f B x n (w + w') =
      genericToNearbyStalkHom Λ f B x n w + genericToNearbyStalkHom Λ f B x n w' := by
  have h := (congrArg (schemeSectionsRestrict Λ x n) (genericToNearbyHom_add Λ f B n w w')).trans
    (schemeSectionsRestrict_add Λ x n _ _)
  delta genericToNearbyStalkHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

/-- `genericToNearbyStalkHom` commutes with precomposition by the pullback of an endomorphism of
`Λ[-n]`. -/
theorem genericToNearbyStalkHom_precomp {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (n : ℤ)
    (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    genericToNearbyStalkHom Λ f B x n
        (L((toSpecZ (traitNearbyModel ι f).generic)^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map m ≫ genericToNearbyStalkHom Λ f B x n w := by
  have h := (congrArg (schemeSectionsRestrict Λ x n)
    (genericToNearbyHom_precomp Λ f B n m w)).trans (schemeSectionsRestrict_precomp Λ x n m _)
  delta genericToNearbyStalkHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

theorem comp_map_comp_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b : C}
    {c d : D} (p : c ⟶ F.obj a) (q : F.obj b ⟶ d) {g g' : a ⟶ b} (hg : g = g') :
    p ≫ F.map g ≫ q = p ≫ F.map g' ≫ q := by
  rw [hg]

/-- **Equivariance on the stalk cohomology.** Through `pointSectionsHomEquiv`,
`genericToNearbyStalkHom` carries the action `w ↦ (w restricted along g_σ) ≫ e_σ` on the
geometric generic fibre to the stalk action of `σ` on the cohomology of the nearby cycles. -/
theorem pointSectionsHomEquiv_symm_genericToNearbyStalkHom_action {F : Type u} [CommRing F]
    (x : Spec (.of F) ⟶ strictChartSpecial ι f) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) (n : ℤ)
    (w : schemeSectionsUnit Λ (traitNearbyModel ι f).generic n ⟶
      L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)) :
    (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))).symm
        (genericToNearbyStalkHom Λ f B x n
          (schemeSectionsRestrict Λ (traitNearbyModelGalois f σ hσ).generic n w ≫
            traitNearbyGenericTransport Λ f B σ hσ)) =
      ((DerivedCategory.homologyFunctor _ n).map
        (pointStalkAction Λ f (chartNearbyCycles Λ ι f B) (nearbyCyclesAction Λ f B) x σ hσ τ
          hx)).hom
        ((pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))).symm
          (genericToNearbyStalkHom Λ f B x n w)) := by
  have h₁ := genericToNearbyStalkHom_action Λ f B x σ hσ τ hx n w
  have h₂ := pointSectionsHomEquiv_pointStalkAction Λ f (chartNearbyCycles Λ ι f B)
    (nearbyCyclesAction Λ f B) x σ hσ τ hx n
    ((pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B))).symm
      (genericToNearbyStalkHom Λ f B x n w))
  have hes := AddEquiv.apply_symm_apply
    (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B)))
    (genericToNearbyStalkHom Λ f B x n w)
  have h₃ := h₂.trans (comp_map_comp_of_eq L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧) _ _ hes)
  have key := h₁.trans ((Category.assoc _ _ _).trans h₃.symm)
  exact (AddEquiv.symm_apply_eq
    (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj (chartNearbyCycles Λ ι f B)))).mpr key

end Nearby

section IdentityChart

variable {k : Type u} [Field k]

local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X₀ : Scheme.{u}} (b : Spec (.of (endRing k)) ⟶ X₀) (C : DΛ[Λ, X₀])

/-- `genericToStrictGenericHom` is additive. -/
theorem genericToStrictGenericHom_add (n : ℤ)
    (w w' : schemeSectionsUnit Λ (M₀).generic n ⟶
      L(((M₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ (L((b)^*⟦Λ⟧).obj C))) :
    genericToStrictGenericHom Λ b C n (w + w') =
      genericToStrictGenericHom Λ b C n w + genericToStrictGenericHom Λ b C n w' := by
  have h := (congrArg (schemeSectionsTransport Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n)
    ((congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C)
      (Preadditive.add_comp _ _ _ w w' ((leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
          (L((b)^*⟦Λ⟧).obj C)))).trans (Preadditive.add_comp _ _ _ _ _ _))).trans
    (schemeSectionsTransport_add Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n _ _)
  delta genericToStrictGenericHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

/-- `genericToStrictGenericHom` commutes with precomposition by the pullback of an endomorphism
of `Λ[-n]`. -/
theorem genericToStrictGenericHom_precomp (n : ℤ) (m : specZUnitShift Λ n ⟶ specZUnitShift Λ n)
    (w : schemeSectionsUnit Λ (M₀).generic n ⟶
      L(((M₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ (L((b)^*⟦Λ⟧).obj C))) :
    genericToStrictGenericHom Λ b C n (L((toSpecZ (M₀).generic)^*⟦Λ⟧).map m ≫ w) =
      L((toSpecZ (Spec (.of (endGenericClosure k))))^*⟦Λ⟧).map m ≫
        genericToStrictGenericHom Λ b C n w := by
  have h := (congrArg (schemeSectionsTransport Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n)
    ((congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C)
      (Category.assoc (L((toSpecZ (M₀).generic)^*⟦Λ⟧).map m) w ((leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
          (L((b)^*⟦Λ⟧).obj C)))).trans (Category.assoc _ _ _))).trans
    (schemeSectionsTransport_precomp Λ (finiteFourierTargetGenericFibreIso k).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n m _)
  delta genericToStrictGenericHom
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

end IdentityChart

section PointSections

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {F : Type u} [CommRing F]

/-- Under the inverse of `pointSectionsHomEquiv`, precomposition with `Lπ^*` of the
multiplication by `a ∈ Γ Λ` on `Λ[-n]` is the multiplication by `a`. -/
theorem pointSectionsHomEquiv_symm_precomp (n : ℤ) (P : DΛ[Λ, Spec (.of F)]) (a : MonObj.Γ Λ)
    (v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ P) :
    (pointSectionsHomEquiv Λ n P).symm
        (L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).map ((shiftFunctor _ (-n)).map
          ((DerivedCategory.singleFunctor _ 0).map (specZScalars Λ a).unop.asHom)) ≫ v) =
      a • (pointSectionsHomEquiv Λ n P).symm v := by
  rw [AddEquiv.symm_apply_eq, pointSectionsHomEquiv_smul, AddEquiv.apply_symm_apply]

end PointSections

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "x₀" => finiteFourierTargetPoint k
local notation "j₀" => fourierStrictGenericPoint k
local notation "g∞" => fourierStrictTargetMap (infiniteFourierTargetTrait k)
set_option quotPrecheck false in
local notation "C∞" => ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
set_option quotPrecheck false in
local notation "B∞" => infiniteFourierTargetComplex ℓ ψ K
set_option quotPrecheck false in
local notation "G∞[" n "]" =>
  infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) n

/-- `strictGenericToFourierHom` is additive. -/
theorem strictGenericToFourierHom_add (n : ℤ)
    (u u' : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ g∞)^*⟦Λℓ⟧).obj C∞) :
    strictGenericToFourierHom ℓ ψ K n (u + u') =
      strictGenericToFourierHom ℓ ψ K n u + strictGenericToFourierHom ℓ ψ K n u' := by
  have h := (congrArg (· ≫ (infiniteFourierGenericRestrictionIso ℓ ψ K).hom)
    (Preadditive.add_comp _ _ _ u u'
      ((leftDerivedUpperStarCompOfEq Λℓ (rfl : j₀ ≫ g∞ = j₀ ≫ g∞)).hom.app C∞))).trans
    (Preadditive.add_comp _ _ _ _ _ _)
  delta strictGenericToFourierHom
  exact_opaque [compactifiedArithmeticFourier, boundedConstructibleArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso] h

/-- `strictGenericToFourierHom` commutes with precomposition. -/
theorem strictGenericToFourierHom_precomp (n : ℤ)
    (m : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ g∞)^*⟦Λℓ⟧).obj C∞) :
    strictGenericToFourierHom ℓ ψ K n (m ≫ u) = m ≫ strictGenericToFourierHom ℓ ψ K n u := by
  have h := (congrArg (· ≫ (infiniteFourierGenericRestrictionIso ℓ ψ K).hom)
    (Category.assoc m u
      ((leftDerivedUpperStarCompOfEq Λℓ (rfl : j₀ ≫ g∞ = j₀ ≫ g∞)).hom.app C∞))).trans
    (Category.assoc _ _ _)
  delta strictGenericToFourierHom
  exact_opaque [compactifiedArithmeticFourier, boundedConstructibleArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso] h

end Fourier

end Langlands.Henniart.Laumon

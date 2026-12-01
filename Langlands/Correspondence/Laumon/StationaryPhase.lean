import Langlands.Correspondence.Laumon.FourierFiniteCycles

/-!
# The stationary phase at infinity

The chart `(D × D') ×_{D'} S_∞ → S_∞` of Laumon (2.3.3.1) maps to the identity chart of the
henselian trait `S_∞` at `∞'`. The nearby cycles of the compactified transform on the identity
chart are compared with the stalks of the vanishing cycles of the shifted extended kernel at the
geometric points of the special fibre `D × s̄`. The comparison uses the trait restriction of the
compactified transform, the proper exchange of nearby cycles, the map from nearby to vanishing
cycles and the restriction of the special-fibre direct image to a point. The statement says that
these restrictions present the generic monodromy of the transform at `∞'` as the product of the
stalks at the geometric points outside the open of lissity, compatibly with the Galois group of
the trait, which permutes these points.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Transport

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The transport by `σ` of the stalk coefficient complex of `C` from a point `x'` to a point `x`
of the special fibre, induced by maps `act σ : L(s_σ)^* C ⟶ C`, for a map `τ` of the point with
`x ≫ s_σ = Spec τ ≫ x'`. For `x' = x` it is `pointStalkAction`. -/
def pointStalkTransport
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x x' : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x') :
    pointStalkComplex Λ f C x' ⟶ pointStalkComplex Λ f C x :=
  let move : L((x ≫ strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ L((x)^*⟦Λ⟧).obj C :=
    (leftDerivedUpperStarComp Λ x (strictChartSpecialGalois f σ hσ)).hom.app _ ≫
      L((x)^*⟦Λ⟧).map (act σ hσ)
  let transport : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj (L((x')^*⟦Λ⟧).obj C) ⟶
      L((x)^*⟦Λ⟧).obj C :=
    (leftDerivedUpperStarComp Λ (Spec.map (CommRingCat.ofHom τ)) x').inv.app _ ≫
      eqToHom (congrArg (fun y : Spec (.of F) ⟶ strictChartSpecial ι f => (L((y)^*⟦Λ⟧)).obj C)
        hx.symm) ≫ move
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj (L((x')^*⟦Λ⟧).obj C)) ≫
        L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app
            (L((x')^*⟦Λ⟧).obj C)) ≫
        transport))

/-- The transport from a point to itself is the action `pointStalkAction`. -/
theorem pointStalkTransport_self
    (C : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
    {F : Type u} [CommRing F] (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x) :
    pointStalkTransport Λ f C act x x σ hσ τ hx = pointStalkAction Λ f C act x σ hσ τ hx :=
  rfl

end Transport

section Geometry

variable (k : Type u) [Field k]

/-- The section `∞ × D'` of the proper projection `D × D' → D'`: the point at infinity of the
relative projective line `ℙ¹_{D'}`. -/
def infiniteFourierInfinity :
    (fourierDualCompletion k).left ⟶ (Scheme.overProjectiveLine (fourierDualCompletion k)).left :=
  ProjectiveLine.infinity (fourierDualCompletion k).left

theorem infiniteFourierInfinity_comp :
    infiniteFourierInfinity k ≫ infiniteFourierProjection k = 𝟙 (fourierDualCompletion k).left :=
  ProjectiveLine.infinity_over (S := (fourierDualCompletion k).left)

/-- The section `∞` of the arithmetic chart `(D × D') ×_{D'} S_∞ → S_∞` at infinity, given by the
point at infinity of the source projective line `D`. -/
def infiniteFourierInfinitySection :
    Spec (.of (endRing k)) ⟶
      pullback (infiniteFourierProjection k) (infiniteFourierTargetTrait k) :=
  pullback.lift (infiniteFourierTargetTrait k ≫ infiniteFourierInfinity k) (𝟙 _)
    (by rw [Category.assoc, infiniteFourierInfinity_comp, Category.comp_id, Category.id_comp])

/-- The rational point `(∞, ∞')` of the arithmetic chart at infinity over the closed point of
`S_∞`. -/
def infiniteFourierInfinityPoint :
    Spec (.of k) ⟶ pullback (infiniteFourierProjection k) (infiniteFourierTargetTrait k) :=
  Spec.map (CommRingCat.ofHom (endResidue k)) ≫ infiniteFourierInfinitySection k

theorem infiniteFourierInfinityPoint_comp :
    infiniteFourierInfinityPoint k ≫
        fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k) =
      Spec.map (CommRingCat.ofHom (endResidue k)) := by
  simp [infiniteFourierInfinityPoint, infiniteFourierInfinitySection, fourierTraitProjection]

/-- The geometric point `(∞, s̄)` of the special fibre `D × s̄` of the strict chart at infinity. -/
abbrev infiniteFourierInfinityStrictPoint :
    Spec (.of (strictResidueRing k)) ⟶
      fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k) :=
  rationalStrictChartPoint (infiniteFourierInfinityPoint k) (infiniteFourierInfinityPoint_comp k)

/-- The map of strict charts induced by the projection `(D × D') ×_{D'} S_∞ → S_∞`, from the
chart at infinity to the identity chart of the trait. -/
abbrev infiniteFourierChartMap :=
  strictChartMap (endStrictRingHom k) (f₂ := 𝟙 (Spec (.of (endRing k))))
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (Category.comp_id _)

/-- The map of special fibres `D × s̄ → s̄` induced by the projection. -/
abbrev infiniteFourierChartSpecialMap :=
  strictChartSpecialMap (endStrictRingHom k) (f₂ := 𝟙 (Spec (.of (endRing k))))
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (Category.comp_id _)

/-- The morphism of nearby-cycles models induced by the projection. -/
abbrev infiniteFourierChartModelMap :=
  traitNearbyModelMap (endStrictRingHom k) (f₂ := 𝟙 (Spec (.of (endRing k))))
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (Category.comp_id _)

/-- The geometric point `(∞, s̄)` lies over the geometric special point of the trait. -/
theorem infiniteFourierInfinityStrictPoint_comp :
    infiniteFourierInfinityStrictPoint k ≫ infiniteFourierChartSpecialMap k =
      finiteFourierTargetPoint k := by
  apply pullback.hom_ext
  · simp only [infiniteFourierInfinityStrictPoint, infiniteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, strictChartMap,
      pullback.map, Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst,
        infiniteFourierInfinityPoint, infiniteFourierInfinitySection, fourierTraitProjection,
        pullback.lift_snd, Category.comp_id]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [infiniteFourierInfinityStrictPoint, infiniteFourierChartSpecialMap,
      finiteFourierTargetPoint, rationalStrictChartPoint, strictChartSpecialMap, pullback.map,
      Category.assoc, pullback.lift_snd, Category.comp_id]

/-- On the identity chart of the trait at infinity, the restriction to `D'` factors through the
strict target. -/
theorem infiniteFourierTargetChart_comp :
    strictChartStructure (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) ≫
        fourierStrictTargetMap (infiniteFourierTargetTrait k) =
      strictChartProjection (endStrictRingHom k) (𝟙 (Spec (.of (endRing k)))) ≫
        infiniteFourierTargetTrait k := by
  rw [fourierStrictTargetMap, ← Category.assoc, ← pullback.condition, Category.comp_id]

/-- The geometric points of the special fibre `D × s̄` of the strict chart at infinity that lie
over the geometric special point `s̄` of the trait and outside the open `U × s̄`, for an open
`U ⊆ A`. They correspond to the points of `D − U` with values in the residue field of `s̄`. -/
abbrev infiniteFourierSingularPoints (U : (fourierLine k).left.Opens) : Type u :=
  {x : Spec (.of (strictResidueRing k)) ⟶
      fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k) //
    x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k ∧
      ∀ y : Spec (.of (strictResidueRing k)), x y ∉ infiniteFourierLisseSpecialOpen k U}

end Geometry

section Comparison

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The pullback `M̄_K|_{S_∞}` of the compactified transform to the henselian trait at `∞'`. -/
abbrev infiniteFourierTargetComplex (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  L((infiniteFourierTargetTrait k)^*⟦Λ⟧).obj ((compactifiedArithmeticFourier ℓ ψ).obj K).obj

/-- The nearby cycles of the compactified transform on the identity chart of the henselian trait
at `∞'`: the generic monodromy of the transform at `∞'`. -/
abbrev infiniteFourierTargetNearbyCycles (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :=
  chartNearbyCycles Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
    (infiniteFourierTargetComplex ℓ ψ K)

/-- The map of trait restrictions of the compactified transform induced by a morphism of
inputs. -/
abbrev infiniteFourierTargetComplexMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    infiniteFourierTargetComplex ℓ ψ K ⟶ infiniteFourierTargetComplex ℓ ψ K' :=
  L((infiniteFourierTargetTrait k)^*⟦Λ⟧).map
    ((boundedConstructible _).ι.map ((compactifiedArithmeticFourier ℓ ψ).map g))

/-- The map `B̄_K[1] ⟶ B̄_{K'}[1]` of shifted compactified kernels induced by a morphism of
inputs. -/
abbrev infiniteFourierShiftedKernelMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    infiniteFourierShiftedKernel ℓ ψ K ⟶ infiniteFourierShiftedKernel ℓ ψ K' :=
  (shiftFunctor _ (1 : ℤ)).map ((boundedConstructible _).ι.map ((extendedFourierKernel k ℓ ψ).map g))

/-- The map of chart kernels at infinity induced by a morphism of inputs. -/
abbrev infiniteFourierChartKernelMap (ψ : AddChar k (PadicAlgCl ℓ))
    {K K' : Dᵇc((fourierLine k).left)⟦Λ⟧} (g : K ⟶ K') :
    infiniteFourierChartKernel ℓ ψ K ⟶ infiniteFourierChartKernel ℓ ψ K' :=
  L((pullback.fst (infiniteFourierProjection k) (infiniteFourierTargetTrait k))^*⟦Λ⟧).map
    (infiniteFourierShiftedKernelMap ℓ ψ g)

/-- The comparison on the identity chart of the trait at infinity, from the pullback of the
compactified transform to the direct image of the pulled-back kernel along the strict chart at
infinity. It is the trait restriction map `infiniteFourierTraitRestrictionMap`, transported along
the isomorphism `strictChart (𝟙) ≅ S^nr` with the counit of that structure map. -/
def infiniteFourierTargetComparison (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    strictChartPullback Λ (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetComplex ℓ ψ K) ⟶
      R((infiniteFourierChartMap k)_*⟦Λ⟧).obj
        (strictChartPullback Λ (endStrictRingHom k)
          (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
          (infiniteFourierChartKernel ℓ ψ K)) :=
  let p := infiniteFourierProjection k
  let b := infiniteFourierTargetTrait k
  let e := strictChartStructure (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))
  let c := infiniteFourierChartMap k
  let Y := L((fourierStrictSourceMap p b)^*⟦Λ⟧).obj (infiniteFourierShiftedKernel ℓ ψ K)
  have hc : fourierStrictProjection p b = c ≫ e :=
    (strictChartMap_structure (endStrictRingHom k) (f₂ := 𝟙 (Spec (.of (endRing k))))
      (fourierTraitProjection p b) (Category.comp_id _)).symm
  (leftDerivedUpperStarComp Λ (strictChartProjection (endStrictRingHom k)
      (𝟙 (Spec (.of (endRing k))))) b).inv.app _ ≫
    (leftDerivedUpperStarCompOfEq Λ (infiniteFourierTargetChart_comp k)).hom.app _ ≫
    L((e)^*⟦Λ⟧).map (infiniteFourierTraitRestrictionMap ℓ ψ K) ≫
    L((e)^*⟦Λ⟧).map (eqToHom (congrArg (fun h => (R((h)_*⟦Λ⟧)).obj Y) hc)) ≫
    L((e)^*⟦Λ⟧).map ((rightDerivedLowerStarComp Λ c e).inv.app Y) ≫
    (derivedUpperStarLowerStarAdjunction Λ e).counit.app _ ≫
    R((c)_*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ
      (strictChartProjection (endStrictRingHom k) (fourierTraitProjection p b))
      (pullback.fst p b)).hom.app (infiniteFourierShiftedKernel ℓ ψ K))

/-- The map `Ψ_{S_∞}(M̄_K) ⟶ Rc_{s*} Φ(B̄_K[1])` on the special fibre `s̄` of the identity chart:
the nearby cycles of `infiniteFourierTargetComparison`, the proper exchange of nearby cycles along
the strict chart at infinity (SGA 7 XIII (2.1.7.1)) and the direct image of the map from nearby
to vanishing cycles of the vanishing-cycles triangle. -/
def infiniteFourierExchange (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) :
    infiniteFourierTargetNearbyCycles ℓ ψ K ⟶
      R((infiniteFourierChartSpecialMap k)_*⟦Λ⟧).obj (infiniteFourierChartVanishingCycles ℓ ψ K) :=
  ((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).nearbyCycles Λ).map
      (infiniteFourierTargetComparison ℓ ψ K) ≫
    ((infiniteFourierChartModelMap k).pushforwardExchange Λ).app
      (strictChartPullback Λ (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartKernel ℓ ψ K)) ≫
    R((infiniteFourierChartSpecialMap k)_*⟦Λ⟧).map
      (chartVanishingTriangle Λ
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (strictChartPullback Λ (endStrictRingHom k)
          (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
          (infiniteFourierChartKernel ℓ ψ K))).mor₂

/-- The restriction `Ψ_{S_∞}(M̄_K)_{s̄} ⟶ RΦ(B̄_K[1])_x` from the generic monodromy of the transform
at `∞'` to the stalk of the vanishing cycles at a geometric point `x` of `D × s̄` over `s̄`. It is
the stalk at `s̄` of `infiniteFourierExchange`, followed by the restriction of the stalk at `s̄` of
the special-fibre direct image to the stalk at `x`. -/
def infiniteFourierStalkRestriction (ψ : AddChar k (PadicAlgCl ℓ))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (x : Spec (.of (strictResidueRing k)) ⟶
      fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (hx : x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k) :
    L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K) ⟶
      L((x)^*⟦Λ⟧).obj (infiniteFourierChartVanishingCycles ℓ ψ K) :=
  L((finiteFourierTargetPoint k)^*⟦Λ⟧).map (infiniteFourierExchange ℓ ψ K) ≫
    (leftDerivedUpperStarCompOfEq Λ hx).hom.app _ ≫
    L((x)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ (infiniteFourierChartSpecialMap k)).counit.app
        (infiniteFourierChartVanishingCycles ℓ ψ K))

end Comparison

section Conditions

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The conditions at one input `K` of the stationary phase at infinity, for chosen
vanishing-cycles maps `S` on the strict chart at infinity: the map from nearby to vanishing cycles
of the pulled-back kernel `B_K` is an isomorphism; for every open `U ⊆ A` on which the cohomology
sheaves of `K` are lisse, `RΦ(B_K)` vanishes on `U × s̄` and the restrictions
`Ψ_{S_∞}(M̄_K)_{s̄} ⟶ RΦ(B_K)_x` exhibit the generic monodromy of the transform at `∞'` as the
product of the stalks at the geometric points `x` of `D × s̄` over `s̄` outside `U × s̄`; the
restrictions intertwine the action of the arithmetic Galois group of the trait on the generic
monodromy with its action on the stalks, which moves the stalk at `x'` to the stalk at `x` when
`σ` maps `x` to `x'`; and they are natural in `K`. -/
def IsInfiniteFourierStationaryPhase (ψ : AddChar k (PadicAlgCl ℓ))
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))
    (K : Dᵇc((fourierLine k).left)⟦Λ⟧) : Prop :=
  IsIso (chartVanishingTriangle Λ
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (strictChartPullback Λ (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartKernel ℓ ψ K))).mor₂ ∧
  (∀ U : (fourierLine k).left.Opens,
    (∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
      (curveCohomologySheaf ℓ (fourierLine k).left K n))) →
    IsZero (L(((infiniteFourierLisseSpecialOpen k U).ι)^*⟦Λ⟧).obj
        (infiniteFourierChartVanishingCycles ℓ ψ K)) ∧
      Nonempty (IsLimit (Fan.mk
        (L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K))
        (fun x : infiniteFourierSingularPoints k U =>
          infiniteFourierStalkRestriction ℓ ψ K x.1 x.2.1)))) ∧
  (∀ (σ : Gal(endGenericClosure k/endField k))
    (x x' : Spec (.of (strictResidueRing k)) ⟶
      fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (hx : x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k)
    (hx' : x' ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k)
    (h : x ≫ strictChartSpecialGalois
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)) σ
        (strictRingGalois_comp_endStrictRingHom σ) =
      Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫ x'),
    pointComplexMap Λ (infiniteFourierStalkRestriction ℓ ψ K x' hx') ≫
        pointStalkTransport Λ
          (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
          (infiniteFourierChartVanishingCycles ℓ ψ K) (S.act Λ (infiniteFourierChartKernel ℓ ψ K))
          x x' σ (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ) h =
      rationalPointStalkAction Λ (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction Λ (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ ≫
        pointComplexMap Λ (infiniteFourierStalkRestriction ℓ ψ K x hx)) ∧
  ∀ (K' : Dᵇc((fourierLine k).left)⟦Λ⟧) (g : K ⟶ K')
    (x : Spec (.of (strictResidueRing k)) ⟶
      fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (hx : x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k),
    infiniteFourierStalkRestriction ℓ ψ K x hx ≫
        L((x)^*⟦Λ⟧).map
          (S.map Λ (L((strictChartProjection (endStrictRingHom k)
            (fourierTraitProjection (infiniteFourierProjection k)
              (infiniteFourierTargetTrait k)))^*⟦Λ⟧).map
            (infiniteFourierChartKernelMap ℓ ψ g))) =
      L((finiteFourierTargetPoint k)^*⟦Λ⟧).map
          (((traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (.of (endRing k))))).nearbyCycles
            Λ).map (L((strictChartProjection (endStrictRingHom k)
              (𝟙 (Spec (.of (endRing k)))))^*⟦Λ⟧).map
              (infiniteFourierTargetComplexMap ℓ ψ g))) ≫
        infiniteFourierStalkRestriction ℓ ψ K' x hx

end Conditions

/-- **The stationary phase at infinity** (Laumon, (2.3.3.1)(i)–(iii), p. 161; SGA 7 XIII
(2.1.7.1)). Let `ψ ≠ 1`, `K` a bounded constructible complex on `A`, `M̄_K` its compactified
transform on `D'`, and `B_K` the shifted extended kernel pulled back to the chart
`(D × D') ×_{D'} S_∞` at `∞'`. For perverse `K`, the generic monodromy `Ψ_{S_∞}(M̄_K)_{s̄}` of the
transform at `∞'` and the stalks of `RΦ(B_K)` at the geometric points of `D × s̄` over `s̄` have
cohomology only in degree `−1`. There are vanishing-cycles maps `S` on the chart at infinity,
satisfying `VanishingCyclesMaps.IsSystem`, such that every `K` satisfies
`IsInfiniteFourierStationaryPhase`: the nearby cycles of `B_K` map isomorphically to its vanishing
cycles, which vanish over every open of lissity `U` of `K`, and the generic monodromy is the
product of the stalks of `RΦ(B_K)` at the geometric points over `s̄` outside `U × s̄`, compatibly
with the Galois action of the trait, which permutes these points, and naturally in `K`. -/
def FourierInfinityStationaryPhaseStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 →
    (∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (letI : (fourierLine k).left.Over (Spec (.of k)) := ⟨(fourierLine k).hom⟩;
        WeilComplex.IsCurvePerverse ((weilRealization k ℓ (fourierLine k)).obj K)) →
      (∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (𝟙 (Spec (.of (endRing k)))) (infiniteFourierTargetNearbyCycles ℓ ψ K)
        (finiteFourierTargetPoint k) n)) ∧
      ∀ x : Spec (.of (strictResidueRing k)) ⟶
          fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k),
        x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k →
        ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
          (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
          (infiniteFourierChartVanishingCycles ℓ ψ K) x n)) ∧
    ∃ S : VanishingCyclesMaps (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)),
      S.IsSystem ∧ ∀ K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧,
        IsInfiniteFourierStationaryPhase ℓ ψ S K

end Langlands.Henniart.Laumon

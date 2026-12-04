import Langlands.Correspondence.Laumon.InfiniteFourierZeroInfinityEquivariance

/-!
# Reduction of the global monodromy comparison for `F^(0,∞')` to stationary phase

Laumon 1987, (2.5.5), printed p. 168, identifies the generic monodromy at `∞'` of the transform
`M = FTψ(j_!F[1])[-1]` of a lisse sheaf `F` on `𝔾_m`, tame at `∞`, with `F^(0,∞')(F|η₀)`
(`LocalFourierZeroInfinityGlobalMonodromyStatement`). By the stationary phase (2.3.3.1)(iii),
p. 161, this monodromy is the product of the stalks of the vanishing cycles of the kernel at the
two points `(0, ∞')` and `(∞, ∞')` outside `𝔾_m × ∞'`. By Lemme (2.4.2.1), p. 162, these stalks
are `F^(0,∞')(F|η₀)` and `F^(∞,∞')(F|η_∞)`, and the second vanishes because `F` is tame at `∞`
((2.5.3), p. 165).

This module proves that `FourierInfinityStationaryPhaseStatement` and the four propositions of
`Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs` imply
`LocalFourierZeroInfinityGlobalMonodromyStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- The stationary phase at infinity, the nearby description of the generic monodromy, the
singular points of `𝔾_m` and the two stalk statements imply the global monodromy comparison for
`F^(0,∞')`. -/
def LocalFourierZeroInfinityGlobalMonodromyReductionStatement : Prop :=
  FourierInfinityStationaryPhaseStatement.{u} →
    InfiniteFourierTargetMonodromyStatement.{u} →
      InfiniteFourierGmSingularPointsStatement.{u} →
        LocalFourierZeroInfinityGlobalStalkStatement.{u} →
          LocalFourierInfinityInfinityGlobalVanishingStatement.{u} →
            LocalFourierZeroInfinityGlobalMonodromyStatement.{u}

section Bridges

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- Degree `-1` of the stalk at `(∞, ∞')` of the global vanishing cycles is the one of the
vanishing cycles on the chart of the stationary phase. -/
theorem isZero_infiniteFourierChartStalk_infinityInfinity {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (h : IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (LocalFourierPhase.globalChart k .infinityInfinity)
      (localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1))) :
    IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (infiniteFourierChartVanishingCycles ℓ ψ K)
      (localFourierGlobalStrictPoint k .infinityInfinity) (-1)) :=
  h

/-- The restriction from the nearby stalk at `s̄` to the stalk at `(0, ∞')` in degree `-1`, as an
isomorphism onto the stalk of the global vanishing cycles, when it is invertible. -/
def zeroInfinityStalkRestrictionIso {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (h : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
        (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
          (localFourierGlobalStrictPoint_zeroInfinity_comp k))))) :
    pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) (-1) ≅
      pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (LocalFourierPhase.globalChart k .zeroInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
        (localFourierGlobalStrictPoint k .zeroInfinity) (-1) :=
  @asIso _ _ _ _ _ h

/-- The isomorphism `zeroInfinityStalkRestrictionIso` intertwines the nearby action with the
global stalk action of any system that agrees with the stationary-phase system. -/
theorem zeroInfinityStalkRestrictionIso_comm {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {S₀ : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))}
    (hSP : IsInfiniteFourierStationaryPhase ℓ ψ S₀ K)
    {S₁ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity)}
    (hcan : ∀ σ, localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₀ K σ =
      localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ)
    (h : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
        (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
          (localFourierGlobalStrictPoint_zeroInfinity_comp k)))))
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
            (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) ≫
        (zeroInfinityStalkRestrictionIso h).hom =
      (zeroInfinityStalkRestrictionIso h).hom ≫ (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ) :=
  homology_restriction_zeroInfinity_comm hSP hcan σ

/-- The field monodromy of `(𝓗⁰M)|η_∞'` for `M = FTψ(j_!F[1])[-1]` is equivalent to the one of
`(𝓗⁻¹ FTψ(j_!F[1]))|η_∞'`. -/
def zeroExtensionTransformShiftEquiv (ψ : AddChar k (PadicAlgCl ℓ))
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ
          ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F)) (-1))) :=
  fieldMonodromyShiftEquiv ((boundedConstructibleArithmeticFourier k ℓ ψ).obj (zeroExtendedShift k ℓ F))

/-- An identification of the field monodromy of `(𝓗⁻¹ FTψ(K))|η_∞'` with the nearby stalk, an
equivariant isomorphism of the nearby stalk with the stalk at `(0, ∞')` and an equivariant
isomorphism of that stalk with `F^(0,∞')(V)` give an identification with `F^(0,∞')(V)` of every
representation equivalent to that field monodromy, for the action of any system. -/
theorem exists_localFourierZeroInfinityIdentification_of_restriction
    {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)} (S T : LocalFourierSystem k)
    {S₁ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity)}
    {W : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k)}
    (e : FiniteRepresentation.Equiv W (fieldMonodromyRepresentation ℓ (endField k)
      (endGenericClosure k)
      (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) (-1))))
    (θ₁ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) (-1)) ≃ₗ[PadicAlgCl ℓ]
      (localFourierStalkScalars ℓ).obj
        (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
          (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) (-1)))
    (hθ₁ : IsLocalFourierStalkIdentification ℓ
      (fun σ => (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
            (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K) (-1)))
      θ₁)
    (R : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
        (infiniteFourierTargetNearbyCycles ℓ ψ K) (finiteFourierTargetPoint k) (-1) ≅
      pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (LocalFourierPhase.globalChart k .zeroInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
        (localFourierGlobalStrictPoint k .zeroInfinity) (-1))
    (hR : ∀ σ, (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
            (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) ≫ R.hom =
      R.hom ≫ (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ))
    (d : pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (LocalFourierPhase.globalChart k .zeroInfinity)
        (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
        (localFourierGlobalStrictPoint k .zeroInfinity) (-1) ≅
      localFourierZeroInfinity ℓ ψ V)
    (hd : ∀ σ : Gal(endGenericClosure k/endField k),
      (DerivedCategory.homologyFunctor _ (-1)).map
          (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ) ≫ d.hom =
        d.hom ≫ localFourierZeroInfinityAction ℓ ψ T V σ) :
    ∃ θ : W ≃ₗ[PadicAlgCl ℓ] (localFourierStalkScalars ℓ).obj (localFourierZeroInfinity ℓ ψ V),
      IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ S V) W θ :=
  ⟨_, IsLocalFourierStalkIdentification.trans_equiv
    (IsLocalFourierStalkIdentification.trans_iso ℓ hθ₁ (R ≪≫ d) fun σ =>
      comp_comp_eq_of_comm (hR σ) (hd σ)
        ((isLocalFourierStalkCanonical ℓ ψ .zeroInfinity T S).2 (localFourierInput ℓ V) σ)) e⟩

end Bridges

section Main

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- From the stationary phase, the singular points of `𝔾_m` and the vanishing of the stalk at
`(∞, ∞')`: a system `S₀` on the chart at `∞'`, with the stationary phase for `j_!F[1]`, for which
the restriction to the stalk at `(0, ∞')` is an isomorphism in degree `-1`. -/
theorem exists_stationaryPhase_isIso_zeroInfinity
    (hSP : FourierInfinityStationaryPhaseStatement.{u})
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u})
    (hQinf : LocalFourierInfinityInfinityGlobalVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (hTame : IsTameLisseAt k ℓ .infinity F) :
    ∃ S₀ : VanishingCyclesMaps (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)),
      S₀.IsSystem ∧ IsInfiniteFourierStationaryPhase ℓ ψ S₀ (zeroExtendedShift k ℓ F) ∧
        IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
          (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
            (infiniteFourierStalkRestriction ℓ ψ (zeroExtendedShift k ℓ F)
              (localFourierGlobalStrictPoint k .zeroInfinity)
              (localFourierGlobalStrictPoint_zeroInfinity_comp k)))) := by
  have hSP' := (hSP k ℓ ψ hψ).2
  obtain ⟨S₀, hS₀, hS⟩ := hSP'
  have hK := hS (zeroExtendedShift k ℓ F)
  have hfan := (hK.2.1 (gmOpen k) (isAdicLisseSheaf_zeroExtendedShift k ℓ F)).2
  obtain ⟨hlim⟩ := hfan
  exact ⟨S₀, hS₀, hK, isIso_homology_infiniteFourierStalkRestriction_zeroInfinity hB2 hlim
    (isZero_infiniteFourierChartStalk_infinityInfinity (hQinf k ℓ ψ hψ F hTame))⟩

/-- The assembly of the global monodromy comparison for one lisse sheaf `F` on `𝔾_m`, tame at
`∞`, whose restriction to the punctured trait at the origin is `V`. -/
theorem exists_localFourierZeroInfinityGlobalMonodromy
    (hSP : FourierInfinityStationaryPhaseStatement.{u})
    (hB1 : InfiniteFourierTargetMonodromyStatement.{u})
    (hB2 : InfiniteFourierGmSingularPointsStatement.{u})
    (hQ0 : LocalFourierZeroInfinityGlobalStalkStatement.{u})
    (hQinf : LocalFourierInfinityInfinityGlobalVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (S : LocalFourierSystem k)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k)) (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero))
    (hTame : IsTameLisseAt k ℓ .infinity F)
    (hFV : Nonempty (F.upperStar ℓ (puncturedEndToGm k .zero) ≅ V)) :
    ∃ θ : fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0) ≃ₗ[PadicAlgCl ℓ]
        (localFourierStalkScalars ℓ).obj (localFourierZeroInfinity ℓ ψ V),
      IsLocalFourierStalkIdentification ℓ (localFourierZeroInfinityAction ℓ ψ S V)
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
          (infinityEndLisseSheaf k ℓ (zeroExtensionTransform k ℓ ψ F) 0)) θ := by
  have hSP' := exists_stationaryPhase_isIso_zeroInfinity hSP hB2 hQinf hψ F hTame
  obtain ⟨S₀, hS₀, hK, hiso⟩ := hSP'
  have hQ0' := hQ0 k ℓ ψ hψ F V hFV
  obtain ⟨S₁, T, d, hS₁, hd⟩ := hQ0'
  have hcan := localFourierGlobalStalkAction_zeroInfinity_eq S₀ S₁ hS₀.2.1 hS₁.2.1
    (zeroExtendedShift k ℓ F) hK.1
  have hB1' := hB1 k ℓ ψ (zeroExtendedShift k ℓ F) (-1)
  obtain ⟨θ₁, hθ₁⟩ := hB1'
  exact exists_localFourierZeroInfinityIdentification_of_restriction S T
    (zeroExtensionTransformShiftEquiv ψ F) θ₁ hθ₁
    (zeroInfinityStalkRestrictionIso hiso) (zeroInfinityStalkRestrictionIso_comm hK hcan hiso) d hd

end Main

/-- Choose the stationary-phase system `S₀`. The fan of the stationary phase on `𝔾_m` is a
finite product over the singular points of `𝔾_m`. The image of `(0, ∞')` is one of them, and
every other singular point is the image of `(∞, ∞')`, where the stalk has zero degree `-1`. So
the projection to the factor at `(0, ∞')` is an isomorphism in degree `-1`. Compose the
shift `𝓗⁰(K'[-1]) = 𝓗⁻¹K'`, the nearby description of the monodromy, this restriction and the
stalk comparison at `(0, ∞')`; the actions match by the stationary phase, by the independence of
the global action from the system, and by the independence of the local action. -/
theorem localFourierZeroInfinityGlobalMonodromyReduction :
    LocalFourierZeroInfinityGlobalMonodromyReductionStatement.{u} := by
  intro hSP hB1 hB2 hQ0 hQinf k _ _ ℓ _ _ ψ hψ S F V hTame hFV
  exact exists_localFourierZeroInfinityGlobalMonodromy hSP hB1 hB2 hQ0 hQinf hψ S F V hTame hFV

end Langlands.Henniart.Laumon

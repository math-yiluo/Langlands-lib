import Langlands.Correspondence.Laumon.InfiniteFourierZeroInfinityRestriction
import Langlands.Correspondence.Laumon.LocalFourierStalkCanonicity

/-!
# Equivariance of the restriction to the point `(0, ∞')`

In the proof of Laumon 1987, (2.5.5), printed p. 168, the identification of the generic
monodromy at `∞'` with `F^(0,∞')` respects the arithmetic Galois actions. This module proves the
two facts behind it. Two equivariant systems on the global chart at `∞'` give the same action on
the stalk at `(0, ∞')`, when the nearby-to-vanishing map of the chart kernel is an isomorphism.
The stationary phase (2.3.3.1)(iii), p. 161, makes the restriction from the nearby stalk at `∞'`
to that stalk equivariant, in degree `-1` as well.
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

/-- Two commuting squares and an equality of endomorphisms compose to a commuting square. -/
theorem comp_comp_eq_of_comm {C : Type*} [Category C] {A B D : C} {a : A ⟶ A} {b : B ⟶ B}
    {c c' : D ⟶ D} {f : A ⟶ B} {d : B ⟶ D} (h : a ≫ f = f ≫ b) (hd : b ≫ d = d ≫ c)
    (hl : c = c') : a ≫ f ≫ d = (f ≫ d) ≫ c' := by
  rw [← Category.assoc, h, Category.assoc, hd, hl, Category.assoc]

section Assembly

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The field monodromy of `(𝓗⁰(K[-1]))|η_∞` is equivalent to the one of `(𝓗⁻¹K)|η_∞`. -/
def fieldMonodromyShiftEquiv (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ ((shiftFunctor _ (-1 : ℤ)).obj K) 0))
      (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
        (infinityEndLisseSheaf k ℓ K (-1))) :=
  FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso
    (infinityEndLisseSheafShiftIso k ℓ K (-1) 0 (-1) (by norm_num)))

/-- Two equivariant systems on the global chart at `∞'` give the same arithmetic action on the
stalk at `(0, ∞')` of the vanishing cycles of `K`, when the nearby-to-vanishing map of the
specialization triangle of the chart kernel is an isomorphism. -/
theorem localFourierGlobalStalkAction_zeroInfinity_eq {ψ : AddChar k (PadicAlgCl ℓ)}
    (S S' : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity))
    (hS : S.IsEquivariant) (hS' : S'.IsEquivariant)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hi : IsIso (chartVanishingTriangle (Profinite.padicAlgClRingObj ℓ)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
      (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartKernel ℓ ψ K))).mor₂)
    (σ : Gal(endGenericClosure k/endField k)) :
    localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ =
      localFourierGlobalStalkAction ℓ ψ .zeroInfinity S' K σ :=
  pointStalkAction_congr (Profinite.padicAlgClRingObj ℓ)
    (localFourierGlobalVanishingCycles ℓ ψ .zeroInfinity K)
    (localFourierGlobalStrictPoint k .zeroInfinity)
    (S.act _ ((localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity).obj K))
    (S'.act _ ((localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity).obj K))
    σ (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois (localFourierGlobalPoint k .zeroInfinity)
      (localFourierGlobalPoint_comp k .zeroInfinity) σ)
    (VanishingCyclesMaps.map_act_eq_of_isEquivariant (Profinite.padicAlgClRingObj ℓ) S S' hS hS'
      ((localFourierGlobalKernelFunctor ℓ ψ .zeroInfinity).obj K) σ
      (strictRingGalois_comp_endStrictRingHom σ)
      L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧)
      (L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        (L((strictChartSpecialGalois (LocalFourierPhase.globalChart k .zeroInfinity) σ
          (strictRingGalois_comp_endStrictRingHom σ))^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
            (@asIso _ _ _ _ _ hi))).isIso_hom)

/-- At the image of the closed pair, the global stalk action of a system on the chart at `∞'` is
the transport of that point to itself. -/
theorem localFourierGlobalStalkAction_zeroInfinity_eq_transport {ψ : AddChar k (PadicAlgCl ℓ)}
    (S : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (σ : Gal(endGenericClosure k/endField k)) :
    localFourierGlobalStalkAction ℓ ψ .zeroInfinity S K σ =
      pointStalkTransport (Profinite.padicAlgClRingObj ℓ)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartVanishingCycles ℓ ψ K)
        (S.act (Profinite.padicAlgClRingObj ℓ) (infiniteFourierChartKernel ℓ ψ K))
        (localFourierGlobalStrictPoint k .zeroInfinity)
        (localFourierGlobalStrictPoint k .zeroInfinity) σ
        (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
        (rationalStrictChartPoint_galois (localFourierGlobalPoint k .zeroInfinity)
          (localFourierGlobalPoint_comp k .zeroInfinity) σ) :=
  (pointStalkTransport_self ..).symm

-- Each comparison of the stalk complex on the global chart with the one on the chart of the
-- stationary phase unfolds the global chart and the global kernel.
set_option maxHeartbeats 400000 in
/-- The stationary phase makes the restriction to the stalk at `(0, ∞')` equivariant for the
action of any system that agrees with the stationary-phase system there. -/
theorem pointComplexMap_comp_localFourierGlobalStalkAction_zeroInfinity
    {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {S₀ : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))}
    (hSP : IsInfiniteFourierStationaryPhase ℓ ψ S₀ K)
    {S₁ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity)}
    (hcan : ∀ σ, localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₀ K σ =
      localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ)
    (σ : Gal(endGenericClosure k/endField k)) :
    pointComplexMap (Profinite.padicAlgClRingObj ℓ)
        (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
          (localFourierGlobalStrictPoint_zeroInfinity_comp k)) ≫
        localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ =
      rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
            (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ ≫
        pointComplexMap (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
            (localFourierGlobalStrictPoint_zeroInfinity_comp k)) :=
  (congrArg (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
      (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
        (localFourierGlobalStrictPoint_zeroInfinity_comp k)) ≫ ·)
      ((hcan σ).symm.trans (localFourierGlobalStalkAction_zeroInfinity_eq_transport S₀ K σ))).trans
    (hSP.2.2.1 σ _ _ (localFourierGlobalStrictPoint_zeroInfinity_comp k)
      (localFourierGlobalStrictPoint_zeroInfinity_comp k)
      (rationalStrictChartPoint_galois (localFourierGlobalPoint k .zeroInfinity)
        (localFourierGlobalPoint_comp k .zeroInfinity) σ))

-- The statement compares the stalk complexes on the two charts, as above.
set_option maxHeartbeats 400000 in
/-- The equivariance of `pointComplexMap_comp_localFourierGlobalStalkAction_zeroInfinity` in
degree `-1`. -/
theorem homology_restriction_zeroInfinity_comm {ψ : AddChar k (PadicAlgCl ℓ)}
    {K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    {S₀ : VanishingCyclesMaps (endStrictRingHom k)
      (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))}
    (hSP : IsInfiniteFourierStationaryPhase ℓ ψ S₀ K)
    {S₁ : VanishingCyclesMaps (endStrictRingHom k) (LocalFourierPhase.globalChart k .zeroInfinity)}
    (hcan : ∀ σ, localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₀ K σ =
      localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierTargetNearbyCycles ℓ ψ K)
          (nearbyCyclesAction (Profinite.padicAlgClRingObj ℓ) (𝟙 (Spec (.of (endRing k))))
            (infiniteFourierTargetComplex ℓ ψ K))
          (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ) ≫
      (DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
            (localFourierGlobalStrictPoint_zeroInfinity_comp k))) =
    (DerivedCategory.homologyFunctor _ (-1)).map
        (pointComplexMap (Profinite.padicAlgClRingObj ℓ)
          (infiniteFourierStalkRestriction ℓ ψ K (localFourierGlobalStrictPoint k .zeroInfinity)
            (localFourierGlobalStrictPoint_zeroInfinity_comp k))) ≫
      (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ .zeroInfinity S₁ K σ) :=
  ((Functor.map_comp _ _ _).symm.trans (congrArg (DerivedCategory.homologyFunctor _ (-1)).map
    (pointComplexMap_comp_localFourierGlobalStalkAction_zeroInfinity hSP hcan σ).symm)).trans
    (Functor.map_comp _ _ _)

end Assembly

end Langlands.Henniart.Laumon

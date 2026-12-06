import Langlands.Correspondence.Laumon.TraitNearbySectionsHom
import Langlands.Correspondence.Laumon.SchemeSectionsTransport
import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.FourierGenericRestrictionEquivariance
import Langlands.Correspondence.Laumon.StationaryPhase

/-!
# Sections on the geometric generic fibre of the identity chart at `∞'`

On the identity chart of the end trait, morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric
generic fibre, for `B = Lb^* C`, are identified with morphisms `Lπ^*(Λ[-n]) ⟶ L(j ≫ g)^* C` on
`Spec Ω_s`, where `j` is the geometric generic point of the strict trait and `g` its map to the
target of `b`. For the compactified Fourier transform at `∞'`, these are further identified with
morphisms into the restriction `Lγ^* FTψ(K)` of the affine transform along the geometric generic
point `γ` of `A'` at `∞'`. Both identifications are bijective and carry the generic transport
of `nearbyCyclesAction` to the canonical action of `Spec σ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

section IdentityChart

variable (k : Type u) [Field k]

local notation "ι₀" => endStrictRingHom k
local notation "f₀" => (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "M₀" => traitNearbyModel (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))
local notation "d₀" => finiteFourierTargetGenericFibreIso k
local notation "j₀" => fourierStrictGenericPoint k

/-- The projection of the identity chart is its comparison with the strict trait followed by the
structure map of the strict trait. -/
theorem strictChartProjection_identity :
    strictChartProjection ι₀ f₀ =
      (finiteFourierTargetChartIso k).hom ≫ Spec.map (CommRingCat.ofHom ι₀) :=
  (Category.comp_id _).symm.trans pullback.condition

/-- Under the comparison with `Spec Ω_s`, the geometric generic fibre of the identity chart maps
to the end trait through the geometric generic point of the strict trait. -/
theorem finiteFourierTargetGenericFibreIso_inv_comp :
    (d₀).inv ≫ (M₀).ε ≫ strictChartProjection ι₀ f₀ = j₀ ≫ Spec.map (CommRingCat.ofHom ι₀) :=
  (congrArg (fun t ↦ (d₀).inv ≫ (M₀).ε ≫ t) (strictChartProjection_identity k)).trans <|
    (congrArg ((d₀).inv ≫ ·) (Category.assoc _ _ _).symm).trans <|
      (congrArg (fun t ↦ (d₀).inv ≫ t ≫ Spec.map (CommRingCat.ofHom ι₀))
        (finiteFourierTargetGenericFibreIso_comp k)).trans <|
        (congrArg ((d₀).inv ≫ ·) (Category.assoc _ _ _)).trans (Iso.inv_hom_id_assoc _ _)

/-- The comparison with `Spec Ω_s` carries the automorphism `g_σ` of the geometric generic fibre
to `Spec σ`. -/
theorem finiteFourierTargetGenericFibreIso_hom_galois (σ : Gal(endGenericClosure k/endField k)) :
    (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic ≫ (d₀).hom =
      (d₀).hom ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  pullback.lift_snd _ _ _

/-- The inverse comparison carries `Spec σ` to `g_σ`. -/
theorem finiteFourierTargetGenericFibreIso_inv_galois (σ : Gal(endGenericClosure k/endField k)) :
    (d₀).inv ≫ (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (d₀).inv :=
  (Iso.eq_comp_inv d₀).2 ((Category.assoc _ _ _).trans
    ((congrArg ((d₀).inv ≫ ·) (finiteFourierTargetGenericFibreIso_hom_galois k σ)).trans
      (Iso.inv_hom_id_assoc _ _)))

variable {k} (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X₀ : Scheme.{u}} (b : Spec (.of (endRing k)) ⟶ X₀) (C : DΛ[Λ, X₀])

/-- The geometric generic fibre of the identity chart maps to `X₀` as `Spec Ω_s` does through the
strict trait. -/
theorem finiteFourierTargetGenericFibreIso_inv_comp_target :
    (d₀).inv ≫ ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b = j₀ ≫ fourierStrictTargetMap b := by
  rw [← Category.assoc, ← Category.assoc, finiteFourierTargetGenericFibreIso_inv_comp,
    Category.assoc]

/-- The map `Spec σ` of `Spec Ω_s` lies over `X₀`. -/
theorem fourierStrictGenericPoint_galois_target (σ : Gal(endGenericClosure k/endField k)) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ j₀ ≫ fourierStrictTargetMap b =
      j₀ ≫ fourierStrictTargetMap b := by
  rw [← Category.assoc, fourierStrictGenericPoint_galois, Category.assoc,
    fourierStrictTargetMap_galois]

/-- The automorphism `g_σ` of the geometric generic fibre fixes the composite `ε ≫ π` to
`Spec (endRing k)`, where `π` is the projection from `X^nr`. The map `ε` itself is only
equivariant, `g_σ ≫ ε = ε ≫ strictChartGalois σ` (the square `commSq_ε`), and
`strictChartGalois σ` lies over `Spec (endRing k)`. -/
theorem traitNearbyGenericGalois_projection (σ : Gal(endGenericClosure k/endField k)) :
    (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic ≫
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) = (M₀).ε ≫ strictChartProjection ι₀ f₀ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ strictChartProjection ι₀ f₀)
    (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).commSq_ε.w.symm).trans
      ((Category.assoc _ _ _).trans (congrArg ((M₀).ε ≫ ·)
        (strictChartGalois_projection σ (strictRingGalois_comp_endStrictRingHom σ)))))

/-- The automorphism `g_σ` of the geometric generic fibre lies over `X₀`. -/
theorem traitNearbyGenericGalois_target (σ : Gal(endGenericClosure k/endField k)) :
    (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic ≫
        (((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b) =
      ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (traitNearbyGenericGalois_projection σ))

/-- The identification of morphisms `Lπ^*(Λ[-n]) ⟶ Lε^* B^nr` on the geometric generic fibre of
the identity chart, `B = Lb^* C`, with morphisms `Lπ^*(Λ[-n]) ⟶ L(j ≫ g)^* C` on `Spec Ω_s`:
compose with the comparisons `Lε^* Lπ^* B ≅ L(ε ≫ π)^* B` and `L(ε ≫ π)^* Lb^* C ≅
L((ε ≫ π) ≫ b)^* C`, then transport along the inverse of `𝒳_η̄ ≅ Spec Ω_s`. -/
def genericToStrictGenericHom (n : ℤ)
    (w : schemeSectionsUnit Λ (M₀).generic n ⟶
      L(((M₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ (L((b)^*⟦Λ⟧).obj C))) :
    schemeSectionsUnit Λ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ fourierStrictTargetMap b)^*⟦Λ⟧).obj C :=
  schemeSectionsTransport Λ (d₀).inv (finiteFourierTargetGenericFibreIso_inv_comp_target b) n
    ((w ≫ (leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
          (L((b)^*⟦Λ⟧).obj C)) ≫
      (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C)

/-- `genericToStrictGenericHom` is bijective. -/
theorem bijective_genericToStrictGenericHom (n : ℤ) :
    Function.Bijective (genericToStrictGenericHom Λ b C n) :=
  (bijective_schemeSectionsTransport_of_isIso Λ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n C).comp
    ((bijective_comp_iso_hom ((leftDerivedUpperStarCompOfEq Λ
        (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
          ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).app C).symm).comp
      (bijective_comp_iso_hom ((leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).app
          (L((b)^*⟦Λ⟧).obj C)).symm))

/-- **Equivariance.** `genericToStrictGenericHom` carries the action
`w ↦ (w restricted along g_σ) ≫ e_σ` on the geometric generic fibre to the canonical action of
`Spec σ` on `Spec Ω_s` over `X₀`. -/
theorem genericToStrictGenericHom_action (σ : Gal(endGenericClosure k/endField k)) (n : ℤ)
    (w : schemeSectionsUnit Λ (M₀).generic n ⟶
      L(((M₀).ε)^*⟦Λ⟧).obj (strictChartPullback Λ ι₀ f₀ (L((b)^*⟦Λ⟧).obj C))) :
    genericToStrictGenericHom Λ b C n
        (schemeSectionsRestrict Λ
            (traitNearbyModelGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ)).generic n w ≫
          traitNearbyGenericTransport Λ f₀ (L((b)^*⟦Λ⟧).obj C) σ
            (strictRingGalois_comp_endStrictRingHom σ)) =
      schemeSectionsTransport Λ (Spec.map (CommRingCat.ofHom σ.toRingHom))
        (fourierStrictGenericPoint_galois_target b σ) n (genericToStrictGenericHom Λ b C n w) := by
  have hσ := strictRingGalois_comp_endStrictRingHom σ
  have ha := schemeSectionsTransport_pullbackSquareComparison Λ (M₀).ε (strictChartProjection ι₀ f₀)
    (traitNearbyModelGalois f₀ σ hσ).commSq_ε (strictChartGalois_projection σ hσ) rfl
    (traitNearbyGenericGalois_projection σ) n w
  have hb := schemeSectionsTransport_comp_compOfEq Λ
    (traitNearbyModelGalois f₀ σ hσ).generic (traitNearbyGenericGalois_projection σ) b rfl rfl
    (traitNearbyGenericGalois_target b σ) n
    (w ≫ (leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
          (L((b)^*⟦Λ⟧).obj C))
  have hc := schemeSectionsTransport_comm Λ (d₀).inv (finiteFourierTargetGenericFibreIso_inv_galois k σ)
    (finiteFourierTargetGenericFibreIso_inv_comp_target b) (traitNearbyGenericGalois_target b σ)
    (fourierStrictGenericPoint_galois_target b σ) n
    ((w ≫ (leftDerivedUpperStarCompOfEq Λ
        (rfl : (M₀).ε ≫ strictChartProjection ι₀ f₀ = (M₀).ε ≫ strictChartProjection ι₀ f₀)).inv.app
          (L((b)^*⟦Λ⟧).obj C)) ≫
      (leftDerivedUpperStarCompOfEq Λ (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C)
  have h := (congrArg (schemeSectionsTransport Λ (d₀).inv
      (finiteFourierTargetGenericFibreIso_inv_comp_target b) n)
    ((congrArg (· ≫ (leftDerivedUpperStarCompOfEq Λ
      (rfl : ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b =
        ((M₀).ε ≫ strictChartProjection ι₀ f₀) ≫ b)).inv.app C) ha).trans hb)).trans hc
  delta genericToStrictGenericHom traitNearbyGenericTransport
  exact_opaque [AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq] h

end IdentityChart

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ
local notation "j₀" => fourierStrictGenericPoint k
local notation "g∞" => fourierStrictTargetMap (infiniteFourierTargetTrait k)
set_option quotPrecheck false in
local notation "C∞" => ((compactifiedArithmeticFourier ℓ ψ).obj K).obj
set_option quotPrecheck false in
local notation "M∞" => ((boundedConstructibleArithmeticFourier k ℓ ψ).obj K).obj
set_option quotPrecheck false in
local notation "e∞" => (infiniteFourierGenericRestrictionIso ℓ ψ K).hom
local notation "c∞" => leftDerivedUpperStarCompOfEq Λℓ (rfl : j₀ ≫ g∞ = j₀ ≫ g∞)
set_option quotPrecheck false in
local notation "τ[" σ "]" => Spec.map (CommRingCat.ofHom (σ).toRingHom)
set_option quotPrecheck false in
local notation "sq∞[" σ "]" => (⟨(fourierStrictGenericPoint_galois σ).symm⟩ :
  CommSq j₀ τ[σ] (strictTraitGalois σ) j₀)

/-- The identification of morphisms `Lπ^*(Λ[-n]) ⟶ L(j ≫ g)^* C` on `Spec Ω_s`, for `C` the
compactified Fourier transform of `K` and `g` the map of the strict trait at `∞'` to `D'`, with
morphisms `Lπ^*(Λ[-n]) ⟶ Lγ^* FTψ(K)`: compose with `L(j ≫ g)^* C ≅ Lj^* Lg^* C` and the generic
restriction isomorphism `Lj^* Lg^* C ≅ Lγ^* FTψ(K)` (`infiniteFourierGenericRestrictionIso`). -/
def strictGenericToFourierHom (n : ℤ)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ g∞)^*⟦Λℓ⟧).obj C∞) :
    schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((infiniteFourierGenericToLine k)^*⟦Λℓ⟧).obj M∞ :=
  (u ≫ (c∞).hom.app C∞) ≫ e∞

/-- `strictGenericToFourierHom` is bijective. -/
theorem bijective_strictGenericToFourierHom (n : ℤ) :
    Function.Bijective (strictGenericToFourierHom ℓ ψ K n) :=
  (bijective_comp_iso_hom (infiniteFourierGenericRestrictionIso ℓ ψ K)).comp
    (bijective_comp_iso_hom ((c∞).app C∞))

/-- **Equivariance.** `strictGenericToFourierHom` carries the canonical action of `Spec σ` over
`D'` to its canonical action over `A'`. This is the Galois equivariance of the generic
restriction isomorphism (`isInfiniteFourierGenericRestrictionEquivariant`), with the action over
`D'` written through the pullback comparison of the square `j ∘ Spec σ = σ̃ ∘ j`
(`schemeSectionsTransport_comp_of_pullbackSquareComparison`). -/
theorem strictGenericToFourierHom_action (σ : Gal(endGenericClosure k/endField k)) (n : ℤ)
    (u : schemeSectionsUnit Λℓ (Spec (.of (endGenericClosure k))) n ⟶
      L((j₀ ≫ g∞)^*⟦Λℓ⟧).obj C∞) :
    strictGenericToFourierHom ℓ ψ K n
        (schemeSectionsTransport Λℓ τ[σ]
          (fourierStrictGenericPoint_galois_target (infiniteFourierTargetTrait k) σ) n u) =
      schemeSectionsTransport Λℓ τ[σ]
        (infiniteFourierGenericToLine_galois k σ) n (strictGenericToFourierHom ℓ ψ K n u) := by
  have he := isInfiniteFourierGenericRestrictionEquivariant ℓ ψ K σ
  unfold IsInfiniteFourierGenericRestrictionEquivariant at he
  have h := schemeSectionsTransport_comp_of_pullbackSquareComparison Λℓ j₀ g∞ sq∞[σ]
    (fourierStrictTargetMap_galois (infiniteFourierTargetTrait k) σ)
    (fourierStrictGenericPoint_galois_target (infiniteFourierTargetTrait k) σ)
    (infiniteFourierGenericToLine_galois k σ) e∞
    (by exact_opaque [compactifiedArithmeticFourier, boundedConstructibleArithmeticFourier,
      AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
      AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
      AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
      infiniteFourierGenericRestrictionIso] he) n u
  delta strictGenericToFourierHom
  exact_opaque [compactifiedArithmeticFourier, boundedConstructibleArithmeticFourier,
    AlgebraicGeometry.ProEtale.CondensedRing.pullbackSquareComparison,
    AlgebraicGeometry.ProEtale.CondensedRing.derivedUpperStarLowerStarAdjunction,
    AlgebraicGeometry.ProEtale.CondensedRing.leftDerivedUpperStarCompOfEq,
    infiniteFourierGenericRestrictionIso] h

end Fourier

end Langlands.Henniart.Laumon

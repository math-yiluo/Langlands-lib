import Langlands.Geometry.Building.ScalarExtensionIndependence.TransportCharts

/-! # The factorization of the quasi-split scalar extension with explicit base changes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.GaloisCompatiblePinningData

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (P : GaloisCompatiblePinningData k K G)

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

variable (ℓ) in
/-- The torus of the restricted pinning is the base change of the torus of `P`. -/
@[simp] theorem baseChangeTower_torus :
    (P.baseChangeTower ℓ).torus = (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus :=
  rfl

variable (ℓ) in
/-- The inclusion of the restricted pinning is the base change of the inclusion of `P`. -/
theorem baseChangeTower_inclusion_heq :
    HEq (P.baseChangeTower ℓ).inclusion ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) :=
  HEq.rfl

end Langlands.GroupScheme.GaloisCompatiblePinningData

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

section Uniqueness

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsGalois k K] [FiniteDimensional k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)

/-- **Uniqueness of the Galois scalar extension**, for a torus and an inclusion equal to those of
a pinning. Two injective maps satisfying the Galois scalar extension characterization into an
apartment class of the split torus, at a valuation equal to the normalized prolonged valuation,
agree. -/
theorem eq_of_isGaloisScalarExtension_of_torus_eq {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {t : T.toGrp ⟶ G} (hT : P.torus = T) (ht : HEq P.inclusion t)
    (hj : (torusCentralizer B.i).IsRepresentedBy t) (hjc : IsClosedSubgroup t)
    [Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map t).hom.hom.left]
    (w : Valuation K (WithZero (Multiplicative ℤ))) (hw : henselianExtensionValuation hv hH K = w)
    (A : KPApartmentData (S := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map t) (IntegerValuation.order w))
    (f g : B.ReducedBuilding → A.ReducedBuilding) (hf : Function.Injective f)
    (hfG : IsGaloisScalarExtension K w t B
      (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ T) A
      (henselianRamificationIndex hv hH K) f)
    (hg : Function.Injective g)
    (hgG : IsGaloisScalarExtension K w t B
      (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ T) A
      (henselianRamificationIndex hv hH K) g) : f = g := by
  subst hT
  obtain rfl := eq_of_heq ht
  subst hw
  exact (B.existsUnique_pinnedGaloisBuildingExtension hv hH P hj hjc A).unique ⟨hf, hfG⟩ ⟨hg, hgG⟩

end Uniqueness

section FiniteSeparable

variable {k ℓ K : Type u} [Field k] [Field ℓ] [Field K]
  [Algebra k ℓ] [Algebra k K] [Algebra ℓ K] [IsScalarTower k ℓ K]
  [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring) (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjc : IsClosedSubgroup P.inclusion)
  (C : IntegerValuationBuildingData (henselianExtensionValuation hv hH ℓ) (baseChanged k ℓ G))
  (a : C.S.toGrp ⟶ ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion = C.i)

private instance chartsExplicitSourceSmooth : Smooth (baseChanged k ℓ G).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance
private instance chartsExplicitSourceFiniteType :
    LocallyOfFiniteType (baseChanged k ℓ G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (baseMap k ℓ))
  infer_instance

local notation "hvℓ" => henselianExtensionValuation_surjective hv hH ℓ
local notation "hHℓ" => henselianExtensionValuation_henselian hv hH ℓ
local notation "D" => normalizedSplitChevalleyApartment hv hH P
local notation "e" => torusTowerIso k ℓ K P.torus
local notation "f" => Iso.symm (towerBaseChangeIso k ℓ K G)
local notation "hsq" => towerBaseChangeIso_square k ℓ K P.inclusion

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional ℓ K] [IsGalois ℓ K]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The apartment map of the tower transport of the normalized split apartment is injective. -/
theorem towerTransport_apartmentMap_injective
    [Mono ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion)).hom.hom.left] :
    Function.Injective ((D).transport e f hsq).apartmentMap :=
  KPApartmentData.apartmentMap_injective _ (P.baseChangeTower ℓ).pinning.isConnectedReductive
    ((P.baseChangeTower ℓ).isMaximalTorus_baseChange.isMaximalSplitTorus
      (P.baseChangeTower ℓ).isSplitTorus_baseChange)

omit [FiniteDimensional k ℓ] [Algebra.IsSeparable k ℓ] [FiniteDimensional k K] [IsGalois k K]
  [FiniteDimensional ℓ K] [IsGalois ℓ K] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The base change to `K` of the base change to `ℓ` of the torus of `P` is split. -/
theorem towerTorus_isSplitTorus :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap ℓ K)).obj
      ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus)).toGrp :=
  (P.baseChangeTower ℓ).isSplitTorus_baseChange

omit [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional ℓ K] [IsGalois ℓ K] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom] in
include B hj ha hCa in
/-- The centralizer of the maximal split torus of `C` is represented by the base change of the
inclusion of the torus of `P`. -/
theorem baseChange_represents :
    (torusCentralizer C.i).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion) :=
  baseChangeTower_represents hv hH P B hj C a ha hCa

/-- **The factorization of the quasi-split scalar extension, with explicit base changes.** The
split map over `ℓ` chosen in the construction of `quasiSplitFiniteSeparableExtension` is
injective and equivariant, its apartment chart has Galois fixed values and is affine with linear
part the ramification index of `K/ℓ` times the natural cocharacter map, and its composite with the
embedding is the pinned map over `k`, carried to the iterated base change. -/
theorem quasiSplitFiniteSeparableExtension_factorization' :
    haveI := towerIteratedInclusion_mono (ℓ := ℓ) P hjc
    ∃ (H : C.ReducedBuilding ↪ ((D).transport e f hsq).ReducedBuilding)
      (β : C.Apartment → ((D).transport e f hsq).Apartment),
      (∀ (g : rationalPoints (baseChanged k ℓ G)) (x : C.ReducedBuilding),
        H (g • x) = rationalExtend ℓ K (baseChanged k ℓ G) g • H x) ∧
      (∀ y : C.Apartment, H (C.apartmentMap y) = ((D).transport e f hsq).apartmentMap (β y)) ∧
      (∀ (y : C.Apartment) (σ : K ≃ₐ[ℓ] K),
        RootFunctionFamily.galoisAction ℓ K
          ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) (baseChanged k ℓ G)
          σ (β y).val = (β y).val) ∧
      (∀ (x : C.Apartment) (w : V C.S),
        β ((rootAnnihilator C.i).mkQ w +ᵥ x) =
          (rootAnnihilator ((GroupScheme.baseChange (algebraBaseMap ℓ K)).map
              ((GroupScheme.baseChange (algebraBaseMap k ℓ)).map P.inclusion))).mkQ
            ((henselianRamificationIndex hvℓ hHℓ K : ℝ) • scalarExtensionDirection K
              (Additive.ofMul (torusCentralizerFactor C.i
                (baseChange_represents hv hH P B hj C a ha hCa)) :
                C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus) w) +ᵥ β x) ∧
      ∀ x : B.ReducedBuilding,
        H ((quasiSplitFiniteSeparableExtension hv hH P B hj hjc C a ha hCa).embedding x) =
          (D).reducedBuildingTransportEquiv e f hsq (B.pinnedGaloisBuildingExtension hv hH P hj hjc x) := by
  have := towerIteratedInclusion_mono (ℓ := ℓ) P hjc
  obtain ⟨H, β, heq, hch, hrg, hc, hv', hcomp⟩ :=
    quasiSplitFiniteSeparableExtension_factorization hv hH P B hj hjc C a ha hCa
  refine ⟨H, β, heq, hch, fun y σ => ?_, ?_, hcomp⟩
  · have hy : β y ∈ Set.range β := Set.mem_range_self y
    rw [hrg] at hy
    exact hy σ
  · exact KPApartmentData.vadd_of_basepoint C.apartment _ β _
      ((henselianRamificationIndex hvℓ hHℓ K : ℝ) • scalarExtensionDirection K
        (Additive.ofMul (torusCentralizerFactor C.i
          (baseChange_represents hv hH P B hj C a ha hCa)) :
          C.S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj P.torus))
      (fun w => by rw [hv' w, hc]; rfl)

end FiniteSeparable

end Langlands.Geometry.Building

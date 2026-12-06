import Langlands.Geometry.Building.ScalarExtensionIndependence.SplittingFieldOrigin

/-! # The scalar extension to an intermediate splitting field is the pinned extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

attribute [local instance] Langlands.GroupScheme.GaloisPinningData.baseChangeIsAffineHom

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
  [FiniteDimensional k K] [IsGalois k K] [FiniteDimensional k L] [IsGalois k L]
  [FiniteDimensional K L] [IsGalois K L]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} (hv : Function.Surjective v)
  (hH : HenselianLocalRing v.valuationSubring)
  (P : GaloisCompatiblePinningData k K G)
  (B : IntegerValuationBuildingData v G)
  (hjP : (torusCentralizer B.i).IsRepresentedBy P.inclusion) (hjcP : IsClosedSubgroup P.inclusion)
  (hTL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj P.torus).toGrp)
  (a : (pinnedSplitBuildingData hv hH P B hjP).S.toGrp ⟶
    ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj
      (freshPinning P B hjP L hjcP hTL).torus).toGrp)
  (ha : IsLargestSplitSubtorus a)
  (hCa : a ≫ (GroupScheme.baseChange (algebraBaseMap k K)).map
      (freshPinning P B hjP L hjcP hTL).inclusion =
    (pinnedSplitBuildingData hv hH P B hjP).i)

local notation "C'" => pinnedSplitBuildingData hv hH P B hjP
local notation "Q" => freshPinning P B hjP L hjcP hTL
local notation "hvK" => henselianExtensionValuation_surjective hv hH K
local notation "hHK" => henselianExtensionValuation_henselian hv hH K
local notation "QK" => GaloisCompatiblePinningData.baseChangeTower K (Q)
local notation "hjK" => baseChangeTower_represents hv hH (Q) B hjP (C') a ha hCa
local notation "hjcK" => baseChangeTower_isClosedSubgroup (ℓ := K) (Q) hjcP
local notation "s" => (Additive.ofMul (torusCentralizerFactor B.i hjP) : B.S ⟶ P.torus)
local notation "θ'" => quasiSplitFiniteSeparableExtension (ℓ := K) (K := L) hv hH (Q) B hjP hjcP
  (C') a ha hCa

omit [FiniteDimensional k K] [IsGalois k K] [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The base change of the factorization of the inclusion of the maximal split torus. -/
theorem baseChange_torusCentralizerFactor_comp :
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap k K)).map s) ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion =
      (GroupScheme.baseChange (algebraBaseMap k K)).map B.i := by
  conv_rhs => rw [← torusCentralizerFactor_comp B.i hjP]
  rw [Functor.map_comp]
  rfl

include ha hCa in
/-- **The scalar extension to an intermediate splitting field.** The scalar extension of
`quasiSplitFiniteSeparableExtension` from `k` to the finite Galois splitting field `K` of the
torus of `P`, built through a larger finite Galois extension `L` with the fresh pinning over `L`
and on the building data `pinnedSplitBuildingData`, is the pinned extension of `P`. -/
theorem quasiSplitFiniteSeparableExtension_embedding_eq_pinned (x : B.ReducedBuilding) :
    (θ').embedding x = B.pinnedGaloisBuildingExtension hv hH P hjP hjcP x := by
  have hSB : IsSplitTorus B.S.toGrp := B.isMaximalSplitTorus.isSplitSubtorus.1
  have hs : CommGroupScheme.groupHom s ≫ P.inclusion = B.i := torusCentralizerFactor_comp B.i hjP
  have : Mono ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion).hom.hom.left := by
    let : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap k K)).map
      P.inclusion).hom.hom.left := hjcP.baseChange (algebraBaseMap k K)
    infer_instance
  let o := B.chevalleyPoint hv hH (Q) hjP hjcP
  let c := (C').chevalleyPoint hvK hHK (QK) hjK hjcK
  let α := B.splitApartmentExtension P.inclusion s hs P.isSplitTorus_baseChange
    (normalizedSplitChevalleyApartment hv hH P) o c (henselianRamificationIndex hv hH K : ℝ)
  have hchart : ∀ y : B.Apartment,
      (θ').embedding (B.apartmentMap y) = (normalizedSplitChevalleyApartment hv hH P).apartmentMap (α y) := by
    intro y
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (y -ᵥ o)
    have hy : y = (rootAnnihilator B.i).mkQ w +ᵥ o := by
      rw [show (rootAnnihilator B.i).mkQ w = y -ᵥ o from hw, vsub_vadd]
    rw [hy, quasiSplitFiniteSeparableExtension_apartmentMap_vadd hv hH (Q) B hjP hjcP (C') a ha hCa
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).map s)
      (baseChange_torusCentralizerFactor_comp P B hjP) w]
    dsimp only [α]
    rw [IntegerValuationBuildingData.splitApartmentExtension_mk_vadd,
      IntegerValuationBuildingData.splitApartmentExtension_origin,
      ← B.descentCocharacterMap_eq_scalarExtensionDirection s]
    rfl
  have hgse : IsGaloisScalarExtension K (henselianExtensionValuation hv hH K) P.inclusion B s
      (normalizedSplitChevalleyApartment hv hH P) (henselianRamificationIndex hv hH K) (θ').embedding :=
    ⟨hs, (θ').equivariant, α, hchart,
      B.splitApartmentExtension_mk_vadd P.inclusion s hs P.isSplitTorus_baseChange
        (normalizedSplitChevalleyApartment hv hH P) o c (henselianRamificationIndex hv hH K : ℝ),
      B.splitApartmentExtension_galoisFixed P.inclusion s hs P.isSplitTorus_baseChange
        (normalizedSplitChevalleyApartment hv hH P) o c (henselianRamificationIndex hv hH K : ℝ)
        (galoisAction_chevalleyPoint_baseChangeTower hv hH P B hjP hjcP hTL a ha hCa)⟩
  have huniq := B.existsUnique_pinnedGaloisBuildingExtension hv hH P hjP hjcP
    (normalizedSplitChevalleyApartment hv hH P)
  have h := huniq.unique ⟨(θ').embedding.injective, hgse⟩
    ⟨(B.pinnedGaloisBuildingExtension hv hH P hjP hjcP).injective,
      B.isGaloisScalarExtension_pinnedGaloisBuildingExtension hv hH P hjP hjcP⟩
  exact congrFun h x

end Langlands.Geometry.Building

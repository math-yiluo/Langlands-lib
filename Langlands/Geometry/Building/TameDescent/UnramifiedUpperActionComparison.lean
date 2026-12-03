import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedInertiaComparison
import Langlands.Geometry.Building.TameDescent.IntegerBuildingChartRigidity
import Langlands.Geometry.Building.TameDescent.IntegerFieldBuildingComparison
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison
import Langlands.Geometry.Building.GaloisAffineRootAction
import Langlands.Geometry.Building.UnramifiedBuildingMetricProof

/-! # The common upper building and its coefficient actions -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "K" => inertiaFixedField F

namespace KPBuildingDatum

/-- The upper building, coefficient action and embedding in UR 1–4, together
with the affine-root and metric properties of the coefficient action. -/
structure UnramifiedFixedBuildingData (D : KPBuildingDatum G) where
  upper : MaximalUnramified.BuildingData F (baseChanged F K G)
  coeff : MaximalUnramified.SemilinearApartmentData upper
  chart : ∀ σ : K ≃ₐ[F] K, ∃ a : upper.Apartment ≃ᵃ[ℝ] upper.Apartment,
    upper.apartment.IsChartIso upper.apartment (rationalConjugate F K G σ).toMonoidHom
      1 a (coeff.action σ)
  metric : coeff.MetricRealization
  emb : D.base.ReducedBuilding → upper.ReducedBuilding
  injective : Function.Injective emb
  equivariant : ∀ (g : rationalPoints G) (x : D.base.ReducedBuilding),
    emb (g • x) = rationalExtend F K G g • emb x
  range_eq : Set.range emb = {y | ∀ σ : K ≃ₐ[F] K, coeff.action σ y = y}
  apartments : D.HasUnramifiedApartmentComparison upper coeff emb
  models : ∃ Z : UnramifiedZeroDatum F (baseChanged F K G),
    D.HasUnramifiedModelComparison upper emb Z

set_option maxHeartbeats 2000000 in
/-- Extract UR 1–4 from a datum satisfying unramified descent. On its specified
Galois-stable class, coefficient conjugation acts by affine chart isomorphisms
and preserves the maximal-unramified building metric. -/
theorem SatisfiesUnramifiedDescent.nonempty_fixedBuildingData
    {D : KPBuildingDatum G} (hD : D.SatisfiesUnramifiedDescent) :
    Nonempty D.UnramifiedFixedBuildingData := by
  obtain ⟨T, i, f, hT, hGK, A, Z, h6, hA, emb, hinj, heq, hrange, hap, hmodels⟩ := hD
  let := mono_of_isMaximalSplitTorus hT.2.2.2
  let C := UnramifiedBuildingDescent.buildingData i hGK hT.2.2.2 A Z h6
  let Γ := UnramifiedBuildingDescent.semilinearData i hGK hT.2.2.2 Z h6 hA
  obtain ⟨R⟩ := unramifiedBuildingMetric.{u} F G D.base.isConnectedReductive T i
    hT.2.2.2 A Z h6 hA
  refine ⟨⟨C, Γ, ?_, R, emb, hinj, heq, hrange, hap, hmodels⟩⟩
  intro σ
  refine ⟨KPApartmentData.galoisAffineAction F K i A hA σ, ⟨?_,
    KPApartmentData.transportedRoots_galoisAffineAction F K i A hA σ⟩⟩
  intro g x
  change Γ.action σ (g • C.apartmentMap x) = (_ * 1) • C.apartmentMap _
  rw [Γ.action_smul, Γ.action_apartmentMap, mul_one]
  rfl

end KPBuildingDatum

namespace IntegerValuationBuildingData

variable {k k' : Type u} [Field k] [Field k']
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {H' : GroupScheme (Spec (CommRingCat.of k'))} [IsAffineHom H'.X.hom]
  {v : Valuation k (WithZero (Multiplicative ℤ))} {w : Valuation k' (WithZero (Multiplicative ℤ))}
  {B : IntegerValuationBuildingData v H} {C : IntegerValuationBuildingData w H'}

/-- An isomorphism of integer-valued buildings intertwines chart actions whenever
its surjective rational-point homomorphism intertwines the acting automorphisms. -/
theorem chartIso_intertwines
    (hv : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (hw : ∃ t : k'ˣ, IntegerValuation.order w t = 1)
    {θ : rationalPoints H →* rationalPoints H'} (hθ : Function.Surjective θ)
    {s : rationalPoints H ≃* rationalPoints H} {t : rationalPoints H' ≃* rationalPoints H'}
    (hst : ∀ g, θ (s g) = t (θ g))
    {c : rationalPoints H'} {a : B.Apartment ≃ᵃ[ℝ] C.Apartment}
    {E : B.ReducedBuilding ≃ C.ReducedBuilding} (hE : B.apartment.IsChartIso C.apartment θ c a E)
    {b : B.Apartment ≃ᵃ[ℝ] B.Apartment} {d : C.Apartment ≃ᵃ[ℝ] C.Apartment}
    {σ : Equiv.Perm B.ReducedBuilding} {τ : Equiv.Perm C.ReducedBuilding}
    (hσ : B.apartment.IsChartIso B.apartment s.toMonoidHom 1 b σ)
    (hτ : C.apartment.IsChartIso C.apartment t.toMonoidHom 1 d τ) (x : B.ReducedBuilding) :
    E (σ x) = τ (E x) := by
  have h₁ := hσ.trans hE
  have h₂ := hE.trans hτ
  have hhom : θ.comp s.toMonoidHom = t.toMonoidHom.comp θ := MonoidHom.ext hst
  rw [← hhom] at h₂
  have hsurj : Function.Surjective (θ.comp s.toMonoidHom) := hθ.comp s.surjective
  exact Equiv.congr_fun (chartIso_eq (B := B) (C := C) hv hw hsurj h₁ h₂) x

end IntegerValuationBuildingData

end Langlands.Geometry.Building

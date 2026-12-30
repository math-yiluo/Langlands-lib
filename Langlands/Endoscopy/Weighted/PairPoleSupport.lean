import Langlands.Endoscopy.Weighted.PairPoleDecomposition
import Langlands.Endoscopy.Weighted.PairOffsetUnits
import Langlands.Endoscopy.Weighted.RootPairSquare

/-! # Rational classes supporting the two kinds of positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MulAction Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable LocalModel
open GeometricLie PrimeDescent RationalLie SimultaneousTransfer StableOrbit
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 14000


namespace LocalLieFamily.PairPositions

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "BC" E => GroupScheme.baseChange (algebraBaseMap F E)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

open scoped Classical

/-- Rational classes admitting a fixed torus representative. -/
def torusSupport : Set (LeviClasses (U.y b)) :=
  {c | ∃ a ∈ T₀, a ∈ P.positions c}

private theorem compare_defects {G : Type*} [Group G] {K : Subgroup G}
    {a b o p x y f : G}
    (ha : a⁻¹ * (o * x * f) ∈ K) (hb : b⁻¹ * (p * y * f) ∈ K)
    (hc : Commute b (a⁻¹ * (o * x * f) * (b⁻¹ * (p * y * f))⁻¹)) :
    (a * b⁻¹)⁻¹ * (o * (x * y⁻¹)) * p⁻¹ ∈ K := by
  have he : (a * b⁻¹)⁻¹ * (o * (x * y⁻¹)) * p⁻¹ =
      b * (a⁻¹ * (o * x * f) * (b⁻¹ * (p * y * f))⁻¹) * b⁻¹ := by group
  rw [he, hc.eq, mul_inv_cancel_right]
  exact K.mul_mem ha (K.inv_mem hb)

theorem rootUnit_fixed_iff (hu : ∀ x, Z x ∈ inertiaFixedField F)
    {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    (∀ σ : Δ, σ (P.rootUnit hu).val = (P.rootUnit hu).val) ↔ IsSquare r.value := by
  have he (τ : Gal(Ω/F)) : τ.restrictNormal (L) (P.rootUnit hu).val = (P.rootUnit hu).val ↔
      τ (Z (D.datum.root i)) = Z (D.datum.root i) := by
    rw [← (L).val.injective.eq_iff]
    have hc : (τ.restrictNormal (L) (P.rootUnit hu).val : Ω) = τ ((P.rootUnit hu).val : Ω) :=
      τ.restrictNormal_commutes (L) (P.rootUnit hu).val
    change ((τ.restrictNormal (L) (P.rootUnit hu).val : L) : Ω) = (P.z.value P.a : Ω) ↔ _
    rw [hc]
    change τ (P.z.value P.a : Ω) = (P.z.value P.a : Ω) ↔ _
    rcases P.exceptional.value with h | h
    · rw [h]
    · rw [h, map_neg, neg_inj]
  rw [r.isSquare_iff]
  constructor
  · exact fun h τ => (he τ).mp (h _)
  · intro h σ
    obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    change τ.restrictNormal (L) = σ at hτ
    subst σ
    exact (he τ).mpr (h τ)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates) (hu : ∀ x, Z x ∈ inertiaFixedField F)
local notation "f₀" => P.positionFactor D₀.maps D₀.lift hu

include D₀ hu in
/-- The ratio of two torus representatives intertwines their offsets modulo units. -/
theorem ratio_of_torus (c c' : LeviClasses (U.y b)) {a a' : G₀}
    (ha : a ∈ T₀) (ha' : a' ∈ T₀) (hc : a ∈ P.positions c) (hc' : a' ∈ P.positions c') :
    a * a'⁻¹ ∈ P.offsetIntertwiners c c' := by
  refine ⟨(T₀).mul_mem ha ((T₀).inv_mem ha'), fun σ => ?_⟩
  rw [map_mul, map_inv]
  apply compare_defects ((D₀.torus_mem_iff hu c ha).mp hc σ)
    ((D₀.torus_mem_iff hu c' ha').mp hc' σ)
  have hf := P.positionFactor_torus D₀.maps D₀.lift hu σ
  apply LocalLevi.unramified_torus_commute ha'
  exact (T₀).mul_mem ((T₀).mul_mem ((T₀).inv_mem ha)
      ((T₀).mul_mem ((T₀).mul_mem (P.offset_mem c σ) (P.act_mem σ ha)) hf))
    ((T₀).inv_mem ((T₀).mul_mem ((T₀).inv_mem ha')
      ((T₀).mul_mem ((T₀).mul_mem (P.offset_mem c' σ) (P.act_mem σ ha')) hf)))

include D₀ hu in
theorem eq_of_torus (c c' : LeviClasses (U.y b)) {a a' : G₀}
    (ha : a ∈ T₀) (ha' : a' ∈ T₀) (hc : a ∈ P.positions c) (hc' : a' ∈ P.positions c') :
    c = c' :=
  (P.offsetIntertwiners_nonempty D₀.integral hu c c').mp
    ⟨_, D₀.ratio_of_torus hu c c' ha ha' hc hc'⟩

include D₀ hu in
theorem torusSupport_subsingleton : P.torusSupport.Subsingleton := by
  rintro c ⟨a, ha, hc⟩ c' ⟨a', ha', hc'⟩
  exact D₀.eq_of_torus hu c c' ha ha' hc hc'

include hu in
theorem distinguished_of_lower (hv : ν (Z (D.datum.root i)) = 1)
    (c : LeviClasses (U.y b)) {a : G₀} (ha : a ∈ T₀)
    (s : PoleParameter F) (hc : a * D₀.lower s ∈ P.positions c) :
    c = U.distinguished b := by
  exact (P.distinguished_iff_integral D₀.integral hu c).mpr
    ⟨a, ha, fun σ => D₀.integral_of_lower hu hv c σ ha s ((D₀.lower_mem_iff c ha s).mp hc σ)⟩

include D₀ hu in
theorem torus_of_ne (hv : ν (Z (D.datum.root i)) = 1)
    (c : LeviClasses (U.y b)) (hne : c ≠ U.distinguished b)
    {w : G₀} (hw : w ∈ P.positions c) : ∃ a ∈ T₀, a ∈ P.positions c ∧ a⁻¹ * w ∈ K₀ := by
  obtain ⟨a, ha, h | ⟨s, hs, -⟩⟩ := D₀.cases_of_mem c hw
  · exact ⟨a, ha, h⟩
  · exact (hne (D₀.distinguished_of_lower hu hv c ha s hs)).elim

include D₀ hu in
theorem eq_of_nondistinguished (hv : ν (Z (D.datum.root i)) = 1)
    (h : U.Normalized) (c c' : LeviClasses (U.y b))
    (hc : c ∈ U.baseSupport h b) (hc' : c' ∈ U.baseSupport h b)
    (hn : c ≠ U.distinguished b) (hn' : c' ≠ U.distinguished b) : c = c' := by
  obtain ⟨_, hw⟩ := (P.support h c).mp hc
  obtain ⟨_, hw'⟩ := (P.support h c').mp hc'
  obtain ⟨_, ha, hp, -⟩ := D₀.torus_of_ne hu hv c hn hw
  obtain ⟨_, ha', hp', -⟩ := D₀.torus_of_ne hu hv c' hn' hw'
  exact D₀.eq_of_torus hu c c' ha ha' hp hp'

include D₀ hu in
theorem one_mem_of_square {n : ℤ} (r : ToralPoint.RootSquare F Z i n)
    (hs : IsSquare r.value) : (1 : G₀) ∈ P.positions (U.distinguished b) := by
  apply (D₀.torus_mem_iff hu _ (T₀).one_mem).mpr
  intro σ
  rw [P.offset_origin, map_one, positionFactor, ite_eq_left ((P.rootUnit_fixed_iff hu r).mpr hs σ),
    inv_one, one_mul, one_mul, one_mul]
  exact (K₀).one_mem

include D₀ hu in
/-- In the square case the entire base support is the distinguished class. -/
theorem support_of_square (hv : ν (Z (D.datum.root i)) = 1)
    (h : U.Normalized) {n : ℤ} (r : ToralPoint.RootSquare F Z i n)
    (hs : IsSquare r.value) : U.baseSupport h b = {U.distinguished b} := by
  have he := D₀.one_mem_of_square hu r hs
  ext c
  rw [Set.mem_singleton_iff]
  constructor
  · intro hc
    by_contra hn
    obtain ⟨_, hw⟩ := (P.support h c).mp hc
    obtain ⟨a, ha, hpos, -⟩ := D₀.torus_of_ne hu hv c hn hw
    exact hn (D₀.eq_of_torus hu _ _ ha (T₀).one_mem hpos he)
  · rintro rfl
    exact (P.support h _).mpr ⟨1, he⟩

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted

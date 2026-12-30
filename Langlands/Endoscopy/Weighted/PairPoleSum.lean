import Langlands.Endoscopy.Weighted.PairPoleDegree

/-! # The weighted sum of the pole and torus contributions -/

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
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)
open scoped Classical ENNReal
variable (χ : LeviClasses (U.y b) → ℂ)

/-- The contribution of the classes having a fixed torus representative. -/
def torusWeight : ℂ :=
  letI := (U.orbit b).finite
  letI := Fintype.ofFinite (LeviClasses (U.y b))
  ∑ c, if c ∈ P.torusSupport then χ c else 0

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates) (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 1)
local notation "o" => U.distinguished b

include D₀ hu in
theorem torusWeight_eq {c : LeviClasses (U.y b)} (hc : c ∈ P.torusSupport) :
    P.torusWeight χ = χ c := by
  let := (U.orbit b).finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  unfold torusWeight
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c), ite_eq_left hc]
  intro c' _ hn
  exact ite_eq_right (fun h => hn (D₀.torusSupport_subsingleton hu h hc))

include D₀ hu hv in
theorem count_off_origin (h : U.Normalized) {c : LeviClasses (U.y b)} (hn : c ≠ o) :
    U.baseCosetCount h b c = if c ∈ P.torusSupport then 1 else 0 := by
  split
  · rename_i hc
    obtain ⟨a, -, ha⟩ := hc
    exact D₀.count_of_ne hu hv h hn ((P.support h c).mpr ⟨a, ha⟩)
  · rename_i hc
    apply U.baseCosetCount_zero h b
    intro hs
    obtain ⟨w, hw⟩ := (P.support h c).mp hs
    obtain ⟨a, ha, he, -⟩ := D₀.torus_of_ne hu hv c hn hw
    exact hc ⟨a, ha, he⟩

include D₀ hu hv in
theorem baseCount_eq (h : U.Normalized) {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    U.baseCount h.integral.pinning h.standard b χ = P.torusWeight χ +
      χ (o) * residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) := by
  let := (U.orbit b).finite
  let := Fintype.ofFinite (LeviClasses (U.y b))
  let m := residueExponent (Nat.card 𝓀[F]) (IsSquare r.value)
  have he : χ (o) * m = ∑ c : LeviClasses (U.y b), if c = (o) then χ (o) * m else 0 := by
    simp
  rw [he, torusWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  change χ c * ((U.baseCosetCount h b c).toReal : ℂ) = _
  by_cases ec : c = (o)
  · subst c
    rw [D₀.count_with_torus hu hv h r, ite_eq_left (Eq.refl (o))]
    by_cases hc : (o) ∈ P.torusSupport <;>
      simp [hc, m, ENat.toENNReal_add, ENNReal.toReal_add, mul_add]
  · rw [D₀.count_off_origin hu hv h ec, ite_eq_right ec]
    split <;> simp

include D₀ hu hv in
theorem sum_square (h : U.Normalized) {n : ℤ} (r : ToralPoint.RootSquare F Z i n)
    (hs : IsSquare r.value) (ho : χ (o) = 1) :
    U.baseCount h.integral.pinning h.standard b χ = Nat.card 𝓀[F] := by
  have ht : (o) ∈ P.torusSupport := ⟨1, (T₀).one_mem, D₀.one_mem_of_square hu r hs⟩
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  rw [D₀.baseCount_eq χ hu hv h r, D₀.torusWeight_eq χ hu ht, ho, one_mul,
    residueExponent, ite_eq_left hs, Nat.cast_sub hq.le, Nat.cast_one]
  ring

include D₀ hu hv in
theorem sum_nonsquare (h : U.Normalized) {n : ℤ} (r : ToralPoint.RootSquare F Z i n)
    (hn : ¬ IsSquare r.value) (ho : χ (o) = 1) {c : LeviClasses (U.y b)}
    (hc : c ∈ P.torusSupport) (hw : χ c = -1) :
    U.baseCount h.integral.pinning h.standard b χ = Nat.card 𝓀[F] := by
  rw [D₀.baseCount_eq χ hu hv h r, D₀.torusWeight_eq χ hu hc, hw, ho, one_mul,
    residueExponent, ite_eq_right hn, Nat.cast_add, Nat.cast_one]
  ring

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted

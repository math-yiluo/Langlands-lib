import Langlands.Endoscopy.Weighted.PairPoleInversion

/-! # The number of fixed pole residues -/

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
open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
open scoped Classical ENNReal
open _root_.Polynomial

/-- Exponent in the nonzero fixed point equation for the residue action. -/
def residueExponent (q : ℕ) (fixed : Prop) : ℕ := if fixed then q - 1 else q + 1

section Roots
variable {k : Type*} [Field k] {q : ℕ} {a x : k}

private theorem inv_iff (ha : a ≠ 0) : x = a⁻¹ ↔ a * x = 1 :=
  ⟨fun h => by rw [h, mul_inv_cancel₀ ha], fun h => eq_inv_of_mul_eq_one_left (by rwa [mul_comm])⟩

theorem residueStep_iff (hq : 1 < q) (fixed : Prop) (ha : a ≠ 0) (hx : x ≠ 0) :
    x = residueStep q fixed a x ↔ x ^ residueExponent q fixed = a⁻¹ := by
  rw [residueStep, residueExponent]
  split
  · have he : x ^ q = x ^ (q - 1) * x := by
      rw [← pow_succ, Nat.sub_add_cancel hq.le]
    rw [he, ← mul_assoc, inv_iff ha]
    exact ⟨fun h => mul_right_cancel₀ hx (h.symm.trans (one_mul x).symm),
      fun h => by rw [h, one_mul]⟩
  · rw [pow_succ, inv_iff (mul_ne_zero ha (pow_ne_zero _ hx)), mul_assoc, inv_iff ha]

private theorem card_powers [IsAlgClosed k] {n : ℕ} (hn : (n : k) ≠ 0) (ha : a ≠ 0) :
    ENat.card {x : k | x ^ n = a} = n := by
  have hp : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  have he : {x : k | x ^ n = a} = ↑(nthRootsFinset n a) := by
    ext x
    exact (mem_nthRootsFinset hp a).symm
  rw [he, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, nthRootsFinset_def,
    nthRoots, Multiset.toFinset_card_of_nodup (nodup_roots (separable_X_pow_sub_C a hn ha)),
    IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

private theorem exponent_ne_zero (k : Type*) [Field k] (hq : 1 < q) (h : (q : k) = 0)
    (fixed : Prop) : (residueExponent q fixed : k) ≠ 0 := by
  rw [residueExponent]
  split
  · rw [Nat.cast_sub hq.le, h, Nat.cast_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  · rw [Nat.cast_add, h, zero_add, Nat.cast_one]
    exact one_ne_zero

end Roots

namespace LocalLieFamily.PairPositions
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S} {A : C.ToralModel} {Z : ToralPoint D (SeparableClosure F)}
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} (P : U.PairPositions A b Z i)

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
open PoleParameter
variable (hu : ∀ x, Z x ∈ inertiaFixedField F)
    (hv : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 1)
local notation "res" => lead (P.rootUnit hu) (P.rootUnit_ord hu hv)
local notation "k₀" => IsLocalRing.ResidueField (fixedFieldIntegers F)


private theorem cast_card_zero : ((Nat.card 𝓀[F]) : k₀) = 0 := by
  let := Fintype.ofFinite 𝓀[F]
  rw [← map_natCast (residueToFixedField F), Nat.card_eq_fintype_card,
    FiniteField.cast_card_eq_zero, map_zero]

theorem fixedResidues_eq {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    ∃ a : k₀, a ≠ 0 ∧ D₀.poleResidues (res) =
      {x : k₀ | x ^ residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) = a} := by
  have hq : 1 < Nat.card 𝓀[F] := Finite.one_lt_card
  obtain ⟨a, ha, h⟩ := D₀.fixedPoles_step hu hv r
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  ext x
  change (∃ s ∈ D₀.fixedPoles, res s = x) ↔ x ^ residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) = a⁻¹
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (residueStep_iff hq _ ha (lead_ne_zero _ _ s)).mp ((h s).mp hs)
  · intro hx
    have hn := exponent_ne_zero (k₀) hq cast_card_zero (IsSquare r.value)
    have hx0 : x ≠ 0 := by
      intro he
      have he' : residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) ≠ 0 :=
        fun he' => hn (by rw [he', Nat.cast_zero])
      rw [he, zero_pow he'] at hx
      exact inv_ne_zero ha hx.symm
    obtain ⟨s, hs⟩ := exists_lead _ (P.rootUnit_ord hu hv) hx0
    refine ⟨s, (h s).mpr ?_, hs⟩
    rw [hs]
    exact (residueStep_iff hq _ ha hx0).mpr hx

theorem card_fixedResidues {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    ENat.card (D₀.poleResidues (res)) = residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) := by
  obtain ⟨a, ha, he⟩ := D₀.fixedResidues_eq hu hv r
  let : IsAlgClosed (k₀) := (fixedFieldResidueIsAlgClosure F).isAlgClosed
  rw [he]
  exact card_powers (exponent_ne_zero (k₀) Finite.one_lt_card cast_card_zero _) ha

include D₀ hu hv in
theorem count_with_torus (h : U.Normalized) {n : ℤ} (r : ToralPoint.RootSquare F Z i n) :
    U.baseCosetCount h b (U.distinguished b) =
      (((if U.distinguished b ∈ P.torusSupport then 1 else 0 : ENat) +
        residueExponent (Nat.card 𝓀[F]) (IsSquare r.value) : ENat) : ℝ≥0∞) := by
  rw [D₀.count_distinguished (res) (lead_eq_iff _ (P.rootUnit_ord hu hv)) hu hv h,
    D₀.card_fixedResidues hu hv r]

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted

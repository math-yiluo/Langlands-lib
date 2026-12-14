import Langlands.Covering.KazhdanPatterson.KPTraceCoverSmoothing
import Langlands.Global.AdelicRationalConjugateCountingAllPointsProof

/-! # Growth of subgroup mass on the Kazhdan–Patterson cover -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe w z
open scoped CategoryTheory.MonObj NNReal
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped ENNReal

namespace Langlands.KazhdanPatterson
open Set

/-- Polynomial control of the subgroup mass of conjugates of compact sets,
with the same degree for all compact sets. -/
def kpTraceMassBound {E : Type*} [Group E] [TopologicalSpace E] (Δ : Subgroup E)
    [MeasurableSpace Δ] (vol : Measure Δ) (H : E → ℝ) : Prop :=
  ∃ d : ℕ, ∀ S : Set E, IsCompact S → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E,
    vol.real (Subtype.val ⁻¹' ((fun y => x * y * x⁻¹) '' S)) ≤ B * H x ^ d

private theorem massBound_of_count {E G : Type*} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (Δ : Subgroup E) [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [vol.IsHaarMeasure]
    (p : E →* G) (hp : Continuous p) (Γ : Subgroup G) (j : Γ →* E)
    (hj : ∀ a, p (j a) = a) (hj' : ∀ a, j a ∈ Δ)
    (z : E → Δ) (hz : Continuous z) (hc : ∀ x y, Commute (z y).val x)
    (hi : ∀ x y, z (x * y * x⁻¹) = z y)
    (hs : ∀ w : Δ, ∃ a : Γ, w.val = j a * (z w.val).val)
    (H : G → ℝ) (hcount : ∃ d : ℕ, ∀ C : Set G, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : G,
      let P := (Γ : Set G) ∩ ((fun y => x * y * x⁻¹) '' C)
      P.Finite ∧ (P.ncard : ℝ) ≤ B * H x ^ d) :
    kpTraceMassBound Δ vol (H ∘ p) := by
  classical
  obtain ⟨d, hd⟩ := hcount
  refine ⟨d, fun S hS => ?_⟩
  let C := (fun y => p (y * (z y).val⁻¹)) '' S
  have hC : IsCompact C := hS.image (hp.comp (continuous_id.mul
    (continuous_subtype_val.comp hz).inv))
  let Z := z '' S
  have hZ : vol Z ≠ ∞ := (hS.image hz).measure_lt_top.ne
  obtain ⟨B, hB, h⟩ := hd C hC
  refine ⟨vol.real Z * B, mul_nonneg measureReal_nonneg hB, fun x => ?_⟩
  let P := (Γ : Set G) ∩ ((fun y => p x * y * (p x)⁻¹) '' C)
  obtain ⟨hP, hcard⟩ := h (p x)
  let : Fintype P := hP.fintype
  let l (a : Γ) : Δ := ⟨j a, hj' a⟩
  let U (b : P) := (fun w : Δ => (l ⟨b.val, b.property.1⟩)⁻¹ * w) ⁻¹' Z
  have hsub : (Subtype.val ⁻¹' ((fun y => x * y * x⁻¹) '' S) : Set Δ) ⊆ ⋃ b, U b := by
    rintro w ⟨y, hy, he⟩
    obtain ⟨a, ha⟩ := hs w
    change x * y * x⁻¹ = w.val at he
    rw [← he, hi] at ha
    have heq : x * (y * (z y).val⁻¹) * x⁻¹ = j a := by
      rw [← mul_assoc, mul_assoc (x * y), (hc x⁻¹ y).inv_left.eq,
        ← mul_assoc, ha, mul_inv_cancel_right]
    have hb : a.val ∈ P := by
      refine ⟨a.property, p (y * (z y).val⁻¹), ⟨y, hy, rfl⟩, ?_⟩
      dsimp only
      rw [← map_inv, ← map_mul, ← map_mul, heq, hj]
    refine mem_iUnion.mpr ⟨⟨a.val, hb⟩, y, hy, ?_⟩
    change z y = (l a)⁻¹ * w
    exact (inv_mul_eq_iff_eq_mul.mpr (Subtype.ext (he.symm.trans ha))).symm
  have hU (b : P) : vol (U b) = vol Z := measure_preimage_mul vol _ _
  have hfin : vol (⋃ b, U b) ≠ ∞ := by
    apply ne_of_lt
    refine (measure_iUnion_fintype_le vol U).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun b _ => (hU b).symm ▸ hZ.lt_top
  calc
    _ ≤ vol.real (⋃ b, U b) := measureReal_mono hsub hfin
    _ ≤ ∑ b, vol.real (U b) := measureReal_iUnion_fintype_le U
    _ = vol.real Z * P.ncard := by
      simp only [Measure.real, hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcard measureReal_nonneg


open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "E" => D.cocycle.Extension
open RepresentationGrowth

include hOpen hπ hσ in
/-- Rational conjugate counting controls Haar mass on the product of the
lifted split centre and the rational lift. -/
theorem kpTrace_automorphic_mass (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    {N : ℕ} (ρ : MatrixRepresentation (kpLinearScheme K r) (Fin N))
    (hN : 0 < N) (hρ : IsClosedSubgroup ρ) :
    letI := D.adelicTopology
    ∀ [MeasurableSpace Δ] [BorelSpace Δ] (vol : Measure Δ) [vol.IsHaarMeasure],
      kpTraceMassBound Δ vol (adelicHeight K (kpLinearScheme K r) ρ ∘ kpCoverProjection D) := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  intro _ _ vol _
  obtain ⟨s, hs, hp, hz⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  let δ := (determinantNorm K r).toMonoidHom.comp (kpNumberFieldAdelicProjection D)
  have hc : Continuous δ := (determinantNorm K r).continuous.comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hi (x y : E) : δ (x * y * x⁻¹) = δ y := by
    rw [map_mul, map_mul, map_inv, mul_comm (δ x), mul_inv_cancel_right]
  have hδ (t) : δ (s t) = t := by
    change determinantNorm K r (kpNumberFieldAdelicProjection D (s t)) = t
    rw [hp, determinantNorm_scalarSection hr]
  have hmem (t) : s t ∈ kpSplitCentreLift D := hz ▸ (show s t ∈ s.range from ⟨t, rfl⟩)
  let z (x : E) : Δ := ⟨s (δ x), (le_sup_left : kpSplitCentreLift D ≤ Δ) (hmem _)⟩
  refine massBound_of_count Δ vol (kpCoverProjection D)
    (isFiniteCentralCovering_kpCoverProjection D hOpen hπ).isCoveringMap.continuous
    (rationalSubgroup K (kpLinearScheme K r)) (kpCoverRationalLift D σ)
    (isRationalLift_kpCoverRationalLift D σ hσ) ?_ z ((hs.comp hc).subtype_mk _)
    ?_ (fun x y => Subtype.ext (congrArg s (hi x y))) ?_ _
    (adelicRationalConjugateCountingAllPoints K (kpLinearScheme K r) N ρ hN hρ)
  · intro a
    apply (le_sup_right : σ.range ≤ Δ)
    rw [← range_kpCoverRationalLift D σ]
    exact ⟨a, rfl⟩
  · intro x y
    have h := (kpSplitCentreLift_normal D).conj_mem (s (δ y)) (hmem _) x
    rw [hz] at h
    obtain ⟨t, ht⟩ := h
    have ht' := congrArg δ ht
    rw [hδ, hi, hδ] at ht'
    subst t
    exact (eq_mul_inv_iff_mul_eq.mp ht)
  · intro w
    have hw : w.val ∈ Δ := w.property
    change w.val ∈ kpSplitCentreLift D ⊔ σ.range at hw
    rw [sup_comm] at hw
    obtain ⟨b, hb, c, hc', he⟩ := Subgroup.mem_sup_of_normal_right.mp hw
    rw [hz] at hc'
    obtain ⟨t, rfl⟩ := hc'
    have hb' : δ b = 1 := by
      obtain ⟨g, rfl⟩ := hb
      change determinantNorm K r (kpNumberFieldAdelicProjection D (σ g)) = 1
      rw [hσ, determinantNorm_rational]
    rw [← range_kpCoverRationalLift D σ] at hb
    obtain ⟨a, rfl⟩ := hb
    refine ⟨a, ?_⟩
    change w.val = _ * s (δ w.val)
    rw [← he, map_mul, hb', hδ, one_mul]

end Langlands.KazhdanPatterson

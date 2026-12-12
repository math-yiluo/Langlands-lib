import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCompactWindow

/-! # Integrability of elliptic torus character products from local bounds -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective)

universe u uE uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} {E : Type uE} [Group E] [TopologicalSpace E]

/-- The discriminant-weighted norm of `Θ` is bounded on the regular elliptic points in a
neighborhood of every element. -/
def LocallyBoundedEllipticCharacter (p : E →* GeneralLinear r F) (Θ : E → ℂ) : Prop :=
  ∀ x : E, ∃ B : ℝ, ∀ᶠ y in 𝓝 x,
    IsRegularElliptic (p y) → kpWeylDiscriminantFactor (p y) * ‖Θ y‖ ≤ B

theorem LocallyBoundedEllipticCharacter.exists_bound_on_compact
    {p : E →* GeneralLinear r F} {Θ : E → ℂ} (hΘ : LocallyBoundedEllipticCharacter p Θ)
    {K : Set E} (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K,
      IsRegularElliptic (p y) → kpWeylDiscriminantFactor (p y) * ‖Θ y‖ ≤ B := by
  classical
  choose b hb using hΘ
  let U (x : E) := {y | IsRegularElliptic (p y) → kpWeylDiscriminantFactor (p y) * ‖Θ y‖ ≤ b x}
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover U (fun x _ => hb x)
  refine ⟨∑ x ∈ s, max (b x) 0, Finset.sum_nonneg fun x _ => le_max_right _ _, ?_⟩
  intro y hy hell
  obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy)
  exact ((hyU hell).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun x _ => le_max_right _ _) hx)

section Quotient

variable [CharZero F] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
  [TotallyDisconnectedSpace E] (p : E →* GeneralLinear r F)
  (hp : Function.Surjective p) (T : WeylTorus F r)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ E V} {π : Representation ℂ E W}
  {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}
  (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
  (hc : cρ.character = cπ.character) (Θρ Θπ : E → ℂ)
  (hΘρ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue ρ hρ t (Θρ t))
  (hΘπ : ∀ t, IsRegularElliptic (p t) → HasCharacterValue π hπ t (Θπ t))

local notation "L" => Subgroup.comap p T.val
local notation "Z" => Subgroup.subgroupOf (Subgroup.center E) L

/-- A compact set of representatives and local bounds for the two discriminant-weighted
character norms give integrability for every finite Borel measure on the quotient. -/
theorem integrable_ellipticTorusCharacterProduct_of_compact_representatives
    (hcont : Continuous p) {K : Set L} (hK : IsCompact K)
    (hrep : ∀ t : L, ∃ w ∈ K, ∃ z ∈ Z, t = w * z)
    (hbρ : LocallyBoundedEllipticCharacter p Θρ) (hbπ : LocallyBoundedEllipticCharacter p Θπ)
    [MeasurableSpace (L ⧸ Z)] [BorelSpace (L ⧸ Z)]
    (ν : Measure (L ⧸ Z)) [IsFiniteMeasure ν] :
    Integrable (ellipticTorusCharacterProduct p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ) ν := by
  classical
  have hK' := hK.image (continuous_subtype_val : Continuous ((↑) : L → E))
  obtain ⟨Bρ, hBρ, hbρ'⟩ := hbρ.exists_bound_on_compact hK'
  obtain ⟨Bπ, hBπ, hbπ'⟩ := hbπ.exists_bound_on_compact hK'
  let d : ℝ := Nat.card T.RationalWeylGroup
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hmeas :=
    measurable_ellipticTorusCharacterProduct p hp T cρ cπ hc Θρ Θπ hΘρ hΘπ hcont
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Bρ * Bπ / d) (ae_of_all _ ?_)
  intro q
  induction q using QuotientGroup.induction_on with
  | H t =>
    obtain ⟨w, hw, z, hz, rfl⟩ := hrep t
    have hq : (QuotientGroup.mk (w * z) : L ⧸ Z) = QuotientGroup.mk w := by
      rw [QuotientGroup.eq]
      simpa using Subgroup.inv_mem Z hz
    rw [hq, ellipticTorusCharacterProduct_mk]
    by_cases hell : IsRegularElliptic (p w.val)
    · rw [ite_eq_left hell]
      let a := LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (p w.val))
      have ha : 0 ≤ a := (LocalField.residueNormalizedAbsoluteValue F).nonneg _
      have hΔ : kpWeylDiscriminantFactor (p w.val) = Real.sqrt a := rfl
      have hβ : 0 ≤ kpWeylDiscriminantFactor (p w.val) * ‖Θπ w.val‖ := by
        rw [hΔ]
        positivity
      have hwρ := hbρ' w.val ⟨w, hw, rfl⟩ hell
      have hwπ := hbπ' w.val ⟨w, hw, rfl⟩ hell
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real]
      change ‖a / d‖ * ‖Θρ w.val‖ * ‖Θπ w.val‖ ≤ Bρ * Bπ / d
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hd)]
      calc
        a / d * ‖Θρ w.val‖ * ‖Θπ w.val‖ =
            (kpWeylDiscriminantFactor (p w.val) * ‖Θρ w.val‖ *
              (kpWeylDiscriminantFactor (p w.val) * ‖Θπ w.val‖)) / d := by
          rw [hΔ, mul_mul_mul_comm, ← pow_two, Real.sq_sqrt ha]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hwρ hwπ hβ hBρ) hd
    · rw [ite_eq_right hell, norm_zero]
      exact div_nonneg (mul_nonneg hBρ hBπ) hd

end Quotient

section Cover

attribute [local instance] trivialCoefficientAction

variable [CharZero F] {n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The torus integrands on a cocycle cover by roots of unity are Haar-integrable once the
two characters satisfy the local discriminant bounds. -/
theorem integrable_ellipticTorusCharacterProduct_of_local_bounds
    (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (hr : 0 < r)
    (T : WeylTorus F r) (hT : ∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let L := T.val.comap (projection σ)
    let Q := L ⧸ (Subgroup.center σ.Extension).subgroupOf L
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
      {ρ : Representation ℂ σ.Extension V} {π : Representation ℂ σ.Extension W}
      {hρ : IsAdmissible ρ} {hπ : IsAdmissible π}
      (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
      (hc : cρ.character = cπ.character) (Θρ Θπ : σ.Extension → ℂ)
      (hΘρ : ∀ t, IsRegularElliptic (projection σ t) → HasCharacterValue ρ hρ t (Θρ t))
      (hΘπ : ∀ t, IsRegularElliptic (projection σ t) → HasCharacterValue π hπ t (Θπ t)),
      LocallyBoundedEllipticCharacter (projection σ) Θρ →
      LocallyBoundedEllipticCharacter (projection σ) Θπ →
      Integrable (ellipticTorusCharacterProduct (projection σ) (projection_surjective σ)
        T cρ cπ hc Θρ Θπ hΘρ hΘπ) ν := by
  obtain ⟨g, hg, hC⟩ := hT
  obtain ⟨T, hT⟩ := T
  change glCentralizer g = T at hC
  subst T
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  dsimp only
  intro _ _ ν _ V _ _ W _ _ ρ π hρ hπ cρ cπ hc Θρ Θπ hΘρ hΘπ hbρ hbπ
  have : CompactSpace ((glCentralizer g).comap (projection σ) ⧸
      (Subgroup.center σ.Extension).subgroupOf ((glCentralizer g).comap (projection σ))) :=
    compactSpace_ellipticTorusLift_centralQuotient σ g D hn hA hr hg
  obtain ⟨K, hK, hrep⟩ := exists_isCompact_scalar_mul_glCentralizer hr g hg
  exact integrable_ellipticTorusCharacterProduct_of_compact_representatives
    (projection σ) (projection_surjective σ) ⟨glCentralizer g, hT⟩ cρ cπ hc Θρ Θπ hΘρ hΘπ
    D.continuous_projection (isCompact_ellipticTorusCompactWindow σ g D hn hK)
    (ellipticTorusCompactWindow_meets_central_cosets σ g hA hrep) hbρ hbπ ν

end Cover

end Langlands.KazhdanPatterson

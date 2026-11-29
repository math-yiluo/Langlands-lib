import Langlands.Algebra.InternalSumProjection
import Langlands.Correspondence.Laumon.SlopeSummandTwist

/-!
# Laumon's Proposition (2.1.2.7) from the slope decomposition

Laumon 1987, Proposition (2.1.2.7), pp. 153–154 (compare Katz 1983, pp. 214–215): twisting a
continuous ℓ-adic representation `V` by a line `L` of Swan conductor `1` moves the slopes `< 1`
of `V` into slope `1`, leaves the slopes `> 1` unchanged, and the Swan conductor and the slope-one
part of `V ⊗ L` are computed by the formulas of `SwanOneTensorStatement`.

The proposition `SwanOneTensorReductionStatement` is the implication from the slope
decomposition (`SlopesExactStatement`), the single slope of an irreducible representation
(`IrreducibleSingleSlopeStatement`, used for the line) and the integrality of slopes
(`SlopeIntegralityStatement`) to `SwanOneTensorStatement`; the theorem
`swanOneTensor_of_slopes` proves it. The combinatorial part is `swanOneTensor_of_decomposition`, which
assumes only the properties of the two slope decompositions that are used.
-/

noncomputable section

universe uK uΩ uH uV

open ValuativeRel
open Langlands.Ramification.Local (localAbsoluteUpperRamificationGroup localWildInertia)
open Langlands.Henniart.LocalNumerical (IsLadicContinuous IsLadicDefinedOverFiniteExtension)
open Langlands.LocalGalois.SepClosed (absoluteInertia)
open Langlands.InternalSum (projection)

namespace Langlands.Henniart.Laumon

section Projections

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- A linear endomorphism of the carrier commutes with the action of `h` on `A` if and only if it
commutes with the action of `h` on the twist of `A` by a character. -/
theorem twist_commute_iff (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    (q : A →ₗ[E] A) (h : H) :
    (∀ v, q ((FiniteRepresentation.twist χ A).representation h v) =
        (FiniteRepresentation.twist χ A).representation h (q v)) ↔
      ∀ v, q (A.representation h v) = A.representation h (q v) := by
  change (∀ v, q ((χ h : E) • A.representation h v) = (χ h : E) • A.representation h (q v)) ↔ _
  simp only [map_smul]
  constructor
  · intro hq v
    exact smul_right_injective A (Units.ne_zero (χ h)) (hq v)
  · intro hq v
    rw [hq v]

/-- If the slope summands of the twist of `A` form an internal direct sum of `H`-stable
subspaces, and the slope summands of `A` are preserved by the intertwiners of `A`, then each
projection onto a slope summand of the twist maps every slope summand of `A` into itself. -/
theorem map_projection_twist_le (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    (hBI : DirectSum.IsInternal (slopeSummand f (FiniteRepresentation.twist χ A)))
    (hBs : ∀ (ν : ℝ) (h : H), ∀ v ∈ slopeSummand f (FiniteRepresentation.twist χ A) ν,
      (FiniteRepresentation.twist χ A).representation h v ∈
        slopeSummand f (FiniteRepresentation.twist χ A) ν)
    (hAφ : ∀ (φ : A.representation.IntertwiningMap A.representation) (μ : ℝ),
      (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f A μ)
    (μ ν : ℝ) :
    (slopeSummand f A μ).map (projection hBI ν) ≤ slopeSummand f A μ :=
  hAφ (LinearMap.intertwiningMap_of_isIntertwiningMap A.representation A.representation
    (projection hBI ν) fun h => (twist_commute_iff χ A (projection hBI ν) h).mp
      (Langlands.InternalSum.projection_comm hBI _ (fun i => hBs i h) ν)) μ

/-- If the slope summands of `A` form an internal direct sum of `H`-stable subspaces, and the
slope summands of the twist of `A` are preserved by the intertwiners of the twist, then each
projection onto a slope summand of `A` maps every slope summand of the twist into itself. -/
theorem map_projection_le_twist (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    (hAI : DirectSum.IsInternal (slopeSummand f A))
    (hAs : ∀ (ν : ℝ) (h : H), ∀ v ∈ slopeSummand f A ν,
      A.representation h v ∈ slopeSummand f A ν)
    (hBφ : ∀ (φ : (FiniteRepresentation.twist χ A).representation.IntertwiningMap
        (FiniteRepresentation.twist χ A).representation) (μ : ℝ),
      (slopeSummand f (FiniteRepresentation.twist χ A) μ).map φ.toLinearMap ≤
        slopeSummand f (FiniteRepresentation.twist χ A) μ)
    (μ ν : ℝ) :
    (slopeSummand f (FiniteRepresentation.twist χ A) μ).map (projection hAI ν) ≤
      slopeSummand f (FiniteRepresentation.twist χ A) μ :=
  hBφ (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (projection hAI ν)
    fun h => (twist_commute_iff χ A (projection hAI ν) h).mpr
      (Langlands.InternalSum.projection_comm hAI _ (fun i => hAs i h) ν)) μ

end Projections

section Decomposition

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The conclusion of Laumon's Proposition (2.1.2.7) for the twist of `A` by a character `χ`
that is trivial on the preimage of `G^{1+}` and nontrivial at some element mapped into `G^1`,
assuming of the slope decompositions of `A` and of the twist only: that they are internal direct
sums of `H`-stable subspaces preserved by intertwiners, vanishing outside a finite set `S`; that
the slope-one summand of the twist has no nonzero vector fixed by `G^1`; and that `μ · dim W` is
an integer for every inertia-stable subspace `W` of a slope-`μ` summand of the twist. -/
theorem swanOneTensor_of_decomposition (χ : H →* Eˣ) (A : FiniteRepresentation.{0, uH, uV} E H)
    (hχ : ∀ h, f h ∈ upperPlusRamificationGroup K Ω 1 → χ h = 1) {h₀ : H}
    (hh₀ : f h₀ ∈ localAbsoluteUpperRamificationGroup K Ω 1) (hχ₀ : χ h₀ ≠ 1)
    (hAI : DirectSum.IsInternal (slopeSummand f A))
    (hBI : DirectSum.IsInternal (slopeSummand f (FiniteRepresentation.twist χ A)))
    (hAs : ∀ (ν : ℝ) (h : H), ∀ v ∈ slopeSummand f A ν,
      A.representation h v ∈ slopeSummand f A ν)
    (hBs : ∀ (ν : ℝ) (h : H), ∀ v ∈ slopeSummand f (FiniteRepresentation.twist χ A) ν,
      (FiniteRepresentation.twist χ A).representation h v ∈
        slopeSummand f (FiniteRepresentation.twist χ A) ν)
    (hAφ : ∀ (φ : A.representation.IntertwiningMap A.representation) (μ : ℝ),
      (slopeSummand f A μ).map φ.toLinearMap ≤ slopeSummand f A μ)
    (hBφ : ∀ (φ : (FiniteRepresentation.twist χ A).representation.IntertwiningMap
        (FiniteRepresentation.twist χ A).representation) (μ : ℝ),
      (slopeSummand f (FiniteRepresentation.twist χ A) μ).map φ.toLinearMap ≤
        slopeSummand f (FiniteRepresentation.twist χ A) μ)
    (hBpure : slopeSummand f (FiniteRepresentation.twist χ A) 1 ⊓
      fixedVectors (FiniteRepresentation.twist χ A).representation
        ((localAbsoluteUpperRamificationGroup K Ω 1).comap f) = ⊥)
    (hBint : ∀ (μ : ℝ) (W : Submodule E (FiniteRepresentation.twist χ A)),
      W ≤ slopeSummand f (FiniteRepresentation.twist χ A) μ →
      (∀ h : H, f h ∈ absoluteInertia K Ω → ∀ w ∈ W,
        (FiniteRepresentation.twist χ A).representation h w ∈ W) →
      ∃ n : ℤ, μ * (Module.finrank E W : ℝ) = n)
    (S : Finset ℝ) (hS1 : 1 ∈ S) (hSA : ∀ μ ∉ S, slopeSummand f A μ = ⊥)
    (hSB : ∀ μ ∉ S, slopeSummand f (FiniteRepresentation.twist χ A) μ = ⊥) :
    let B := FiniteRepresentation.twist χ A
    let r₁ : ℝ := Module.finrank (PadicAlgCl ℓ) (slopeSummand f A 1)
    let s₁ : ℝ := ∑ᶠ μ : ℝ,
      μ * (Module.finrank (PadicAlgCl ℓ) ↥(slopeSummand f B μ ⊓ slopeSummand f A 1) : ℝ)
    (∀ μ : ℝ, μ < 1 → slopeSummand f A μ ≤ slopeSummand f B 1) ∧
    (∀ μ : ℝ, 1 < μ → slopeSummand f B μ = slopeSummand f A μ) ∧
    (∀ μ : ℝ, μ < 1 → slopeSummand f B μ ≤ slopeSummand f A 1) ∧
    slopeSummand f A 1 ≤ ⨆ (μ : ℝ) (_ : μ ≤ 1), slopeSummand f B μ ∧
    ladicSwan f B =
      (∑ᶠ (μ : ℝ) (_ : μ < 1), (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)) +
        s₁ + ∑ᶠ (μ : ℝ) (_ : 1 < μ),
          μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ) ∧
    s₁ ≤ r₁ ∧
    (slopeSummand f A 1 ≠ ⊥ →
      (s₁ = r₁ ↔ ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 / r₁ ∧
        slopeSummand f A 1 ⊓ fixedVectors B.representation
          ((localAbsoluteUpperRamificationGroup K Ω (1 - ε)).comap f) = ⊥)) := by
  intro B r₁ s₁
  -- The slope summands of `A` and of `B`, as subspaces of the common carrier.
  let V : ℝ → Submodule E A := slopeSummand f A
  let W : ℝ → Submodule E A := fun μ => slopeSummand f B μ
  have hWI : DirectSum.IsInternal W := hBI
  have hW1 : ∀ μ, μ < 1 → V μ ≤ W 1 := fun μ hμ =>
    slopeSummand_le_twist f χ A one_pos hχ hh₀ hχ₀ hμ
  have hW2 : ∀ μ, 1 < μ → W μ = V μ := fun μ hμ => slopeSummand_twist_of_lt f χ A hχ hμ
  have hW3 : ∀ μ, μ < 1 → W μ ≤ V 1 := fun μ hμ =>
    slopeSummand_twist_le f χ A one_pos hχ hh₀ hχ₀ hμ
  have hSV : ∀ μ ∉ S, V μ = ⊥ := hSA
  have hSW : ∀ μ ∉ S, W μ = ⊥ := hSB
  have hdV : ∀ μ ν, μ ≠ ν → V μ ⊓ V ν = ⊥ := fun _ _ h =>
    Disjoint.eq_bot (hAI.submodule_iSupIndep.pairwiseDisjoint h)
  have hdW : ∀ μ ν, μ ≠ ν → W μ ⊓ W ν = ⊥ := fun _ _ h =>
    Disjoint.eq_bot (hWI.submodule_iSupIndep.pairwiseDisjoint h)
  have hXV : ∀ ν, (V 1).map (projection hWI ν) ≤ V 1 :=
    map_projection_twist_le f χ A hBI hBs hAφ 1
  have hXW : ∀ ν, (W 1).map (projection hAI ν) ≤ W 1 :=
    map_projection_le_twist f χ A hAI hAs hBφ 1
  -- Intersections of slope summands of `A` and of `B`.
  have hVW_gt : ∀ ν, 1 < ν → V 1 ⊓ W ν = ⊥ := fun ν hν => by
    rw [hW2 ν hν]
    exact hdV 1 ν hν.ne
  have hWV_gt : ∀ ν, 1 < ν → W ν ⊓ V 1 = ⊥ := fun ν hν => by
    rw [inf_comm]
    exact hVW_gt ν hν
  have hWV_lt : ∀ ν, ν < 1 → W ν ⊓ V 1 = W ν := fun ν hν => inf_eq_left.mpr (hW3 ν hν)
  have hW1V_lt : ∀ ν, ν < 1 → W 1 ⊓ V ν = V ν := fun ν hν => inf_eq_right.mpr (hW1 ν hν)
  have hW1V_gt : ∀ ν, 1 < ν → W 1 ⊓ V ν = ⊥ := fun ν hν => by
    rw [← hW2 ν hν]
    exact hdW 1 ν hν.ne
  -- `V_1 ⊆ ⊕_{μ ≤ 1} B_μ`.
  have h4 : V 1 ≤ ⨆ (μ : ℝ) (_ : μ ≤ 1), W μ := by
    refine (Langlands.InternalSum.eq_iSup_inf_of_map_projection_le hWI (V 1) hXV).le.trans
      (iSup_le fun ν => ?_)
    rcases le_or_gt ν 1 with hν | hν
    · exact inf_le_right.trans (le_iSup₂_of_le ν hν le_rfl)
    · rw [hVW_gt ν hν]
      exact bot_le
  -- The sums as finite sums over `S`.
  have hr : r₁ = ∑ ν ∈ S, (Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Langlands.InternalSum.finrank_eq_sum_inf hWI (V 1) hXV S hSW)
  have hB1 : (Module.finrank E ↥(W 1) : ℝ) = ∑ ν ∈ S, (Module.finrank E ↥(W 1 ⊓ V ν) : ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (Langlands.InternalSum.finrank_eq_sum_inf hAI (W 1) hXW S hSV)
  have hs : s₁ = ∑ ν ∈ S, ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ) := by
    refine finsum_eq_sum_of_support_subset
      (fun ν : ℝ => ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ)) ?_
    intro ν hν
    rw [Finset.mem_coe]
    by_contra hνS
    apply Function.mem_support.mp hν
    rw [hSW ν hνS, bot_inf_eq, finrank_bot, Nat.cast_zero, mul_zero]
  have hsw : ladicSwan f B = ∑ ν ∈ S, ν * (Module.finrank E ↥(W ν) : ℝ) := by
    refine finsum_eq_sum_of_support_subset (fun ν : ℝ => ν * (Module.finrank E ↥(W ν) : ℝ)) ?_
    intro ν hν
    rw [Finset.mem_coe]
    by_contra hνS
    apply Function.mem_support.mp hν
    rw [hSW ν hνS, finrank_bot, Nat.cast_zero, mul_zero]
  have hsum1 : (∑ᶠ (μ : ℝ) (_ : μ < 1),
      (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)) =
      ∑ ν ∈ S, if ν < 1 then (Module.finrank E ↥(V ν) : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine finsum_cond_eq_sum_of_cond_iff _ fun {ν} hν => ?_
    rw [Finset.mem_filter]
    have hνS : ν ∈ S := by
      by_contra hνS
      apply hν
      rw [hSA ν hνS, finrank_bot, Nat.cast_zero]
    exact ⟨fun h => ⟨hνS, h⟩, fun h => h.2⟩
  have hsum2 : (∑ᶠ (μ : ℝ) (_ : 1 < μ),
      μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)) =
      ∑ ν ∈ S, if 1 < ν then ν * (Module.finrank E ↥(V ν) : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine finsum_cond_eq_sum_of_cond_iff _ fun {ν} hν => ?_
    rw [Finset.mem_filter]
    have hνS : ν ∈ S := by
      by_contra hνS
      apply hν
      rw [hSA ν hνS, finrank_bot, Nat.cast_zero, mul_zero]
    exact ⟨fun h => ⟨hνS, h⟩, fun h => h.2⟩
  -- `dim B_1 = r(V_{[0,1[}) + dim (B_1 ∩ V_1)`.
  have hB1' : (Module.finrank E ↥(W 1) : ℝ) - Module.finrank E ↥(W 1 ⊓ V 1) =
      ∑ ν ∈ S, if ν < 1 then (Module.finrank E ↥(V ν) : ℝ) else 0 := by
    have hterm : ∀ ν ∈ S, (Module.finrank E ↥(W 1 ⊓ V ν) : ℝ) =
        (if ν < 1 then (Module.finrank E ↥(V ν) : ℝ) else 0) +
          (if ν = 1 then (Module.finrank E ↥(W 1 ⊓ V 1) : ℝ) else 0) := by
      intro ν _
      rcases lt_trichotomy ν 1 with hν | rfl | hν
      · rw [hW1V_lt ν hν, ite_eq_left hν, ite_eq_right hν.ne, add_zero]
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left (rfl : (1 : ℝ) = 1), zero_add]
      · rw [hW1V_gt ν hν, ite_eq_right (not_lt.mpr hν.le), ite_eq_right hν.ne', add_zero,
          finrank_bot, Nat.cast_zero]
    rw [hB1, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left hS1]
    ring
  -- (i): the Swan conductor of the twist.
  have h5 : ladicSwan f B =
      (∑ᶠ (μ : ℝ) (_ : μ < 1), (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ)) +
        s₁ + ∑ᶠ (μ : ℝ) (_ : 1 < μ),
          μ * (Module.finrank (PadicAlgCl ℓ) (slopeSummand f A μ) : ℝ) := by
    have hterm : ∀ ν ∈ S, ν * (Module.finrank E ↥(W ν) : ℝ) =
        ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ) +
          (if 1 < ν then ν * (Module.finrank E ↥(V ν) : ℝ) else 0) +
          (if ν = 1 then (Module.finrank E ↥(W 1) : ℝ) - Module.finrank E ↥(W 1 ⊓ V 1)
            else 0) := by
      intro ν _
      rcases lt_trichotomy ν 1 with hν | rfl | hν
      · rw [hWV_lt ν hν, ite_eq_right (not_lt.mpr hν.le), ite_eq_right hν.ne, add_zero,
          add_zero]
      · rw [ite_eq_right (lt_irrefl _), ite_eq_left (rfl : (1 : ℝ) = 1)]
        ring
      · rw [hWV_gt ν hν, ite_eq_left hν, ite_eq_right hν.ne', hW2 ν hν, finrank_bot,
          Nat.cast_zero]
        ring
    rw [hsw, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', ite_eq_left hS1, hB1', hsum1, hsum2, hs]
    ring
  -- (ii): `s(V_1 ⊗ L) ≤ r(V_1)`, termwise.
  have hle : ∀ ν ∈ S, ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ) ≤
      (Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) := by
    intro ν _
    rw [inf_comm (W ν)]
    rcases le_or_gt ν 1 with hν | hν
    · exact mul_le_of_le_one_left (Nat.cast_nonneg _) hν
    · rw [hVW_gt ν hν, finrank_bot, Nat.cast_zero, mul_zero]
  have h6 : s₁ ≤ r₁ := by
    rw [hs, hr]
    exact Finset.sum_le_sum hle
  have hdiff : r₁ - s₁ = ∑ ν ∈ S, ((Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) -
      ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ)) := by
    rw [hr, hs, Finset.sum_sub_distrib]
  have hnonneg : ∀ ν ∈ S, 0 ≤ (Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) -
      ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ) := fun ν hν => sub_nonneg.mpr (hle ν hν)
  have hr0 : V 1 ≠ ⊥ → 0 < r₁ := fun h => by
    change (0 : ℝ) < Module.finrank E ↥(V 1)
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h' => h (Submodule.finrank_eq_zero.mp h'))
  refine ⟨hW1, hW2, hW3, h4, h5, h6, fun hV1 => ⟨fun heq => ?_, fun ⟨ε, hε0, hε1, hfix⟩ => ?_⟩⟩
  · -- Equality forces `B_μ ∩ V_1 = 0` for `μ < 1`, so `V_1 ⊆ B_1`; take `ε = 0`.
    have hsum0 : ∑ ν ∈ S, ((Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) -
        ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ)) = 0 := by
      rw [← hdiff, heq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    have hlt : ∀ ν, ν < 1 → V 1 ⊓ W ν = ⊥ := by
      intro ν hν
      by_cases hνS : ν ∈ S
      · have h := hzero ν hνS
        rw [inf_comm (W ν)] at h
        have h' : (1 - ν) * (Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) = 0 := by
          linear_combination h
        have h'' : (Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) = 0 :=
          (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hν.ne')
        exact Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp h'')
      · rw [hSW ν hνS, inf_bot_eq]
    have hV1W1 : V 1 ≤ W 1 := by
      refine (Langlands.InternalSum.eq_iSup_inf_of_map_projection_le hWI (V 1) hXV).le.trans
        (iSup_le fun ν => ?_)
      rcases lt_trichotomy ν 1 with hν | rfl | hν
      · rw [hlt ν hν]
        exact bot_le
      · exact inf_le_right
      · rw [hVW_gt ν hν]
        exact bot_le
    refine ⟨0, le_rfl, one_div_pos.mpr (hr0 hV1), ?_⟩
    rw [sub_zero]
    exact le_bot_iff.mp ((inf_le_inf_right _ hV1W1).trans hBpure.le)
  · -- Conversely, `B_μ ∩ V_1 = 0` for `μ < 1`: below `1 - ε` by the fixed-space condition,
    -- and on `[1 - ε, 1[` by integrality of `μ · dim (B_μ ∩ V_1)`.
    have hrpos := hr0 hV1
    have hεr : ε * r₁ < 1 := by rwa [lt_div_iff₀ hrpos] at hε1
    have hlt : ∀ ν, ν < 1 → W ν ⊓ V 1 = ⊥ := by
      intro ν hν
      rcases lt_or_ge ν (1 - ε) with hνε | hνε
      · rcases lt_or_ge ν 0 with hneg | hnn
        · rw [show W ν = ⊥ from slopeSummand_of_neg f B hneg, bot_inf_eq]
        refine le_bot_iff.mp (le_trans (le_inf inf_le_right ?_) hfix.le)
        exact inf_le_left.trans ((slopeSummand_le_fixedVectors f B hnn).trans
          (fixedVectors_antitone _ (Subgroup.comap_mono
            (localAbsoluteUpperRamificationGroup_le_upperPlus K Ω hνε))))
      · have hstab : ∀ h : H, f h ∈ absoluteInertia K Ω → ∀ w ∈ W ν ⊓ V 1,
            B.representation h w ∈ W ν ⊓ V 1 := by
          intro h _ w hw
          rw [Submodule.mem_inf] at hw
          change (χ h : E) • A.representation h w ∈ W ν ⊓ V 1
          exact Submodule.mem_inf.mpr ⟨hBs ν h w hw.1, (V 1).smul_mem _ (hAs 1 h w hw.2)⟩
        obtain ⟨n, hn⟩ := hBint ν (W ν ⊓ V 1) inf_le_left hstab
        obtain ⟨m, hm⟩ : ∃ m : ℕ, Module.finrank E ↥(W ν ⊓ V 1) = m := ⟨_, rfl⟩
        have hn' : ν * (m : ℝ) = n := by
          rw [← hm]
          exact hn
        by_contra hne
        have hmpos : (0 : ℝ) < m := by
          rw [← hm]
          exact Nat.cast_pos.mpr
            (Nat.pos_of_ne_zero fun h' => hne (Submodule.finrank_eq_zero.mp h'))
        have hmr : (m : ℝ) ≤ r₁ := by
          rw [← hm]
          change (Module.finrank E ↥(W ν ⊓ V 1) : ℝ) ≤ Module.finrank E ↥(V 1)
          exact_mod_cast Submodule.finrank_mono inf_le_right
        have h1' : (n : ℝ) < m := by
          rw [← hn']
          nlinarith
        have h2' : (m : ℝ) - 1 < n := by
          rw [← hn']
          nlinarith [mul_le_mul_of_nonneg_right hνε hmpos.le,
            mul_le_mul_of_nonneg_left hmr hε0]
        have h1z : n < (m : ℤ) := by exact_mod_cast h1'
        have h2z : (m : ℤ) - 1 < n := by exact_mod_cast h2'
        omega
    have hsum0 : ∑ ν ∈ S, ((Module.finrank E ↥(V 1 ⊓ W ν) : ℝ) -
        ν * (Module.finrank E ↥(W ν ⊓ V 1) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun ν _ => ?_
      rcases lt_trichotomy ν 1 with hν | rfl | hν
      · rw [inf_comm (V 1), hlt ν hν, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
      · rw [inf_comm (V 1), one_mul, sub_self]
      · rw [hVW_gt ν hν, hWV_gt ν hν, finrank_bot, Nat.cast_zero, mul_zero, sub_zero]
    linarith

end Decomposition

/-- Laumon, Proposition (2.1.2.7), pp. 153–154, as a consequence of three inputs: the exactness
of the slope decomposition (`SlopesExactStatement`), the single slope of an irreducible
representation (`IrreducibleSingleSlopeStatement`, in the universe `0` of the carrier of
`ladicCharacterLine`) and the integrality of slopes (`SlopeIntegralityStatement`) imply
`SwanOneTensorStatement`, in the same universes `u₁, u₂, u₃, u₄`. -/
def SwanOneTensorReductionStatement.{u₁, u₂, u₃, u₄} : Prop :=
  SlopesExactStatement.{u₁, u₂, u₃, u₄} →
    IrreducibleSingleSlopeStatement.{u₁, u₂, u₃, 0} →
    SlopeIntegralityStatement.{u₁, u₂, u₃, u₄} →
    SwanOneTensorStatement.{u₁, u₂, u₃, u₄}

/-- Laumon's Proposition (2.1.2.7) (`SwanOneTensorStatement`) follows from the slope
decomposition, the single slope of an irreducible representation (applied to the line, whose
break it locates at `1`) and the integrality of slopes. -/
theorem swanOneTensor_of_slopes.{u₁, u₂, u₃, u₄} :
    SwanOneTensorReductionStatement.{u₁, u₂, u₃, u₄} := by
  intro hSE hIS hSI K _ _ _ _ Ω _ _ _ ℓ _ hℓ H _ _ f hf hI χ hχc hχf hχs A hAc hAf
  have hP : localWildInertia K Ω ≤ f.range :=
    (localWildInertia_le_absoluteInertia K Ω).trans hI
  -- The line has the single slope `s(L) / r(L) = 1`, which locates the break of `χ`.
  obtain ⟨-, hLtop⟩ := hIS K Ω ℓ hℓ H f hf hP (ladicCharacterLine χ) hχc hχf
    (isIrreducible_ladicCharacterLine χ)
  have hrank : ((ladicCharacterLine χ).rank : ℝ) = 1 := by
    rw [FiniteRepresentation.rank, finrank_ladicCharacterLine, Nat.cast_one]
  rw [hχs, hrank, div_one] at hLtop
  obtain ⟨hχ1, h₀, hh₀, hχ₀⟩ := ladicCharacterLine_break f one_pos hLtop
  -- The twist is continuous with a finite model.
  have hBc := isLadicContinuous_twist (continuous_of_isLadicContinuous_ladicCharacterLine hχc) hAc
  have hBf := isLadicDefinedOverFiniteExtension_twist
    (exists_finite_of_isLadicDefinedOverFiniteExtension_ladicCharacterLine hχf) hAf
  obtain ⟨hSE1, hSE2, -⟩ := hSE K Ω ℓ hℓ H f hf hP
  obtain ⟨hAfin, hAI, hAs, -, -, -⟩ := hSE1 A hAc hAf
  obtain ⟨hBfin, hBI, hBs, hBpure, -, -⟩ := hSE1 _ hBc hBf
  obtain ⟨-, hBint, -⟩ := hSI K Ω ℓ hℓ H f hf hI _ hBc hBf
  let S : Finset ℝ := hAfin.toFinset ∪ hBfin.toFinset ∪ {1}
  have hS1 : (1 : ℝ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  have hSA : ∀ μ ∉ S, slopeSummand f A μ = ⊥ := by
    intro μ hμ
    by_contra hne
    exact hμ (Finset.mem_union_left _ (Finset.mem_union_left _ (hAfin.mem_toFinset.mpr hne)))
  have hSB : ∀ μ ∉ S, slopeSummand f (FiniteRepresentation.twist χ A) μ = ⊥ := by
    intro μ hμ
    by_contra hne
    exact hμ (Finset.mem_union_left _ (Finset.mem_union_right _ (hBfin.mem_toFinset.mpr hne)))
  exact swanOneTensor_of_decomposition f χ A hχ1 hh₀ hχ₀ hAI hBI hAs hBs
    (fun φ μ => hSE2 A A φ hAc hAf hAc hAf μ) (fun φ μ => hSE2 _ _ φ hBc hBf hBc hBf μ)
    (hBpure 1 one_pos) hBint S hS1 hSA hSB

end Langlands.Henniart.Laumon

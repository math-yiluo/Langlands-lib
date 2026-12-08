import Langlands.BaseChange.CyclicPrincipalSeriesActualWeylIntertwiner
import Langlands.BaseChange.CyclicPrincipalSeriesBlockReversalImage
import Langlands.Representation.Compact.ProjectionProof

/-!
# Iwahori fixed vectors in the actual block reversal image

Compact averaging identifies the fixed vectors in the image of the
representation intertwiner with the image of its restriction to fixed
vectors. The block-reversal calculation thus describes the actual fixed
vectors by the decreasing Weyl indices.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesActualBlockImage

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesActualWeylIntertwiner
open CyclicPrincipalSeriesBlockReversalImage CyclicPrincipalSeriesWeylEigenvectors

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q)

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "K" => rotationParahoric hπ (BlockShape.singletons (m + 1))
local notation "I" => OpenSubgroup.toSubgroup K

/-- In the common compact evaluation model the range on fixed vectors is
the fixed part of the actual representation range. -/
theorem mem_range_iff_coordinates {z z' : Z}
    (T : (principalSeries hϖ m hq z).IntertwiningMap (principalSeries hϖ m hq z'))
    (R : Module.End ℂ (W → ℂ))
    (hT : ∀ f : fixedVectors (principalSeries hϖ m hq z) I,
      normalizedEvaluateEquiv hπ hϖ hq z' (fixedVectorsMap T I f) =
        R (normalizedEvaluateEquiv hπ hϖ hq z f))
    (f : fixedVectors (principalSeries hϖ m hq z') I) :
    f.val ∈ T.range.toSubmodule ↔ normalizedEvaluateEquiv hπ hϖ hq z' f ∈ LinearMap.range R := by
  let E := normalizedEvaluateEquiv hπ hϖ hq z
  let E' := normalizedEvaluateEquiv hπ hϖ hq z'
  constructor
  · intro hf
    change ∃ x, T x = f.val at hf
    obtain ⟨x, hx⟩ := hf
    let ρ := principalSeries hϖ m hq z
    let σ := principalSeries hϖ m hq z'
    have hρ := principalSeries_smooth hϖ m hq z
    have hσ := principalSeries_smooth hϖ m hq z'
    have hK := isCompact_rotationParahoric hπ (BlockShape.singletons (m + 1))
    let y : fixedVectors ρ I := ⟨Compact.averageMap ρ hρ K hK x,
      Compact.averageMap_mem_fixedVectors ρ hρ K hK x⟩
    have hy := LinearMap.congr_fun (Compact.averageMap_commute ρ σ hρ hσ K hK T) x
    change T y.val = Compact.averageMap σ hσ K hK (T x) at hy
    rw [hx, Compact.averageMap_id σ hσ K hK f.val f.property] at hy
    refine ⟨E y, ?_⟩
    change R (E y) = E' f
    rw [← hT]
    exact congrArg E' (Subtype.ext hy)
  · rintro ⟨x, hx⟩
    let y := E.symm x
    have hy := hT y
    change E' (fixedVectorsMap T I y) = R (E y) at hy
    rw [LinearEquiv.apply_symm_apply, hx] at hy
    exact ⟨y.val, congrArg Subtype.val (E'.injective hy)⟩

/-- The actual image of block reversal has the prescribed decreasing
Weyl span in its Iwahori fixed vectors. -/
def HasActualBlockImage (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (row : Fin (m + 1) → ℕ) (v : W) : Prop :=
  ∃ T : (principalSeries hϖ m hq (z ∘ (v⁻¹ : W))).IntertwiningMap (principalSeries hϖ m hq z),
    ∀ f : fixedVectors (principalSeries hϖ m hq z) I,
      f.val ∈ T.range.toSubmodule ↔ normalizedEvaluateEquiv hπ hϖ hq z f ∈
        Submodule.span ℂ (weylEigenbasis b z hz hreg '' {w | DecreasesInRows row w})

variable [MeasurableSpace F] [BorelSpace F]
  (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
  (hmass : μ.real (𝒪[F] : Set F) = 1)

include hord hmass in
theorem hasActualBlockImage (b : ℂˣ) (hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (row : Fin (m + 1) → ℕ) (hmono : Monotone row)
    (hwall : ∀ i j, j.val = i.val + 1 → row i = row j →
      (z j : ℂ) = (b : ℂ) ^ 2 * (z i : ℂ))
    (v : W) (hv : DecreasesInRows row v) (hvrow : ∀ i, row (v i) = row i) :
    HasActualBlockImage hπ hϖ hq b z hz hreg row v := by
  have hqgt : 1 < q := hq ▸ LocalField.residueCardinality_gt_one F
  have hq₀ : (b : ℂ) ^ 2 ≠ 1 := by
    rw [hb]
    exact_mod_cast hqgt.ne'
  have hq₁ : (b : ℂ) ^ 2 + 1 ≠ 0 := by
    rw [hb, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  obtain ⟨T, R, hR, hT⟩ := hasActualCoordinateIntertwiner_weyl hπ hϖ hq hord μ hmass b hb z v
    (fun i j hij _ => hreg i j hij)
  refine ⟨T, fun f => ?_⟩
  rw [mem_range_iff_coordinates hπ hϖ hq T R hT f,
    range_eq_span_decreasing b z hz hreg hq₀ hq₁ row hmono hwall v hv hvrow hR]

end Langlands.BaseChange.CyclicPrincipalSeriesActualBlockImage

namespace Langlands.BaseChange

open CyclicPrincipalSeriesActualBlockImage CyclicPrincipalSeriesBlockReversalImage

/-- The actual block reversal map has the decreasing Weyl span as the
compact evaluation coordinates of the fixed vectors in its image. -/
def CyclicPrincipalSeriesActualBlockImageStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (_hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (b : ℂˣ) (_hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (row : Fin (m + 1) → ℕ), Monotone row →
    (∀ i j, j.val = i.val + 1 → row i = row j → (z j : ℂ) = (b : ℂ) ^ 2 * (z i : ℂ)) →
    ∀ (v : Equiv.Perm (Fin (m + 1))), DecreasesInRows row v → (∀ i, row (v i) = row i) →
    HasActualBlockImage hπ hϖ hq b z hz hreg row v

theorem cyclicPrincipalSeriesActualBlockImage : CyclicPrincipalSeriesActualBlockImageStatement.{u} := by
  intro F _ _ _ _ _ _ m π hπ ϖ hϖ hord q hq μ _ hmass b hb z hz hreg row hmono hwall v hv hvrow
  exact hasActualBlockImage hπ hϖ hq hord μ hmass b hb z hz hreg row hmono hwall v hv hvrow

end Langlands.BaseChange

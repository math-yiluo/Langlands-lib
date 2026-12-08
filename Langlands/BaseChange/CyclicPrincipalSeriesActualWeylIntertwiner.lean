import Langlands.BaseChange.CyclicPrincipalSeriesSimpleOperator
import Langlands.BaseChange.CyclicPrincipalSeriesWeylIntertwiner
import Langlands.Representation.Smooth.FixedVectors.LawsProof

/-!
# Weyl intertwining operators on the actual principal series

A product of the actual simple maps realizes the normalized coordinate
intertwiner for a Weyl permutation wherever its inversion denominators
are regular.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesActualWeylIntertwiner

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesSimpleOperator
open CyclicPrincipalSeriesNormalizedSimple CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylIntertwiner

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q)

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "EndW" => Module.End ℂ (W → ℂ)
local notation "I" => OpenSubgroup.toSubgroup (rotationParahoric hπ (BlockShape.singletons (m + 1)))

/-- A normalized coordinate intertwiner with an actual representation
intertwiner inducing it on fixed vectors. -/
def HasActualCoordinateIntertwiner (b : ℂˣ) (z z' : Z) (c : ℂ) : Prop :=
  ∃ (T : (principalSeries hϖ m hq z).IntertwiningMap (principalSeries hϖ m hq z'))
    (R : EndW), IsCoordinateIntertwiner b z z' c R ∧
      ∀ f : fixedVectors (principalSeries hϖ m hq z) I,
        normalizedEvaluateEquiv hπ hϖ hq z' (fixedVectorsMap T I f) =
          R (normalizedEvaluateEquiv hπ hϖ hq z f)

theorem HasActualCoordinateIntertwiner.one (b : ℂˣ) (z : Z) :
    HasActualCoordinateIntertwiner hπ hϖ hq b z z 1 := by
  refine ⟨Representation.IntertwiningMap.id _, 1, IsCoordinateIntertwiner.one b z, ?_⟩
  intro f
  rw [fixedVectorsMap_id, LinearMap.id_apply, Module.End.one_apply]

theorem HasActualCoordinateIntertwiner.comp {b : ℂˣ} {z z' z'' : Z} {c c' : ℂ}
    (hT : HasActualCoordinateIntertwiner hπ hϖ hq b z' z'' c')
    (hS : HasActualCoordinateIntertwiner hπ hϖ hq b z z' c) :
    HasActualCoordinateIntertwiner hπ hϖ hq b z z'' (c' * c) := by
  obtain ⟨T, R, hR, hT⟩ := hT
  obtain ⟨S, A, hA, hS⟩ := hS
  refine ⟨T.comp S, R * A, hR.comp hA, ?_⟩
  intro f
  rw [fixedVectorsMap_comp, LinearMap.comp_apply, hT, hS, Module.End.mul_apply]

private theorem regularOnInversions_descend {b : ℂˣ} {z : Z} {w : W}
    (hreg : RegularOnInversions b z w) {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hw : w j < w i) :
    RegularOnInversions b (z ∘ Equiv.swap i j) (w * Equiv.swap i j) := by
  intro r t hrt ht
  have hpair : ¬ (r = i ∧ t = j) := by
    rintro ⟨rfl, rfl⟩
    exact hw.not_gt (by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using ht)
  have hst : Equiv.swap i j r < Equiv.swap i j t := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  exact hreg _ _ hst ht

variable [MeasurableSpace F] [BorelSpace F]
  (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
  (hmass : μ.real (𝒪[F] : Set F) = 1)

include hord hmass in
theorem hasActualCoordinateIntertwiner_simple (b : ℂˣ) (hb : (b : ℂ) ^ 2 = (q : ℂ))
    (z : Z) {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (ha : 1 - (b : ℂ) ^ 2 * ((z i / z j : ℂˣ) : ℂ) ≠ 0) :
    HasActualCoordinateIntertwiner hπ hϖ hq b z (z ∘ Equiv.swap i j) (-1) := by
  refine ⟨normalizedSimpleIntertwiner hϖ hord hq μ hij,
    normalizedSimple (q : ℂ) ((z i / z j : ℂˣ) : ℂ) i j, ?_, ?_⟩
  · simpa only [hb] using isCoordinateIntertwiner_normalizedSimple b z hij ha
  · exact normalizedEvaluateEquiv_normalizedSimpleIntertwiner hϖ hord hq μ hπ hij hmass (hb ▸ ha)

include hord hmass in
/-- The normalized Weyl intertwiner on the actual principal series is regular
when the ratios for the inversions of its Weyl element are regular. -/
theorem hasActualCoordinateIntertwiner_weyl (b : ℂˣ) (hb : (b : ℂ) ^ 2 = (q : ℂ))
    (z : Z) (w : W) (hreg : RegularOnInversions b z w) :
    HasActualCoordinateIntertwiner hπ hϖ hq b (z ∘ (w⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w) := by
  induction w using (measure (permutationInversionCount (m + 1))).wf.induction generalizing z with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      simpa only [inv_one, Equiv.Perm.coe_one, Function.comp_id, permutationInversionCount_one,
        pow_zero] using HasActualCoordinateIntertwiner.one hπ hϖ hq b z
    obtain ⟨k, hk, hdesc⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hw
    let i : Fin (m + 1) := ⟨k, by omega⟩
    let j : Fin (m + 1) := ⟨k + 1, hk⟩
    let s := Equiv.swap i j
    let v := w * s
    let z' := z ∘ s
    have hij : j.val = i.val + 1 := rfl
    have hlt : i < j := by omega
    have hdes : w j < w i := hdesc
    have hlen : permutationInversionCount (m + 1) v + 1 = permutationInversionCount (m + 1) w :=
      permutationInversionCount_mul_simpleReflection hij.symm hdes
    have hv : permutationInversionCount (m + 1) v < permutationInversionCount (m + 1) w := by omega
    have hden : 1 - (b : ℂ) ^ 2 * ((z' i / z' j : ℂˣ) : ℂ) ≠ 0 := by
      rw [show z' i = z j by simp [z', s], show z' j = z i by simp [z', s]]
      intro he
      apply hreg i j hlt hdes
      calc
        _ = 1 * (z i : ℂ) := (one_mul _).symm
        _ = _ := by
          rw [sub_eq_zero.mp he, mul_assoc, Units.val_div_eq_div_val, div_mul_cancel₀ _ (z i).ne_zero]
    have hS := ih v hv z' (regularOnInversions_descend hreg hij hdes)
    have hT := hasActualCoordinateIntertwiner_simple hπ hϖ hq hord μ hmass b hb z' hij hden
    have htarget : z' ∘ s = z := by
      funext r
      simp only [z', s, Function.comp_apply, Equiv.swap_apply_self]
    have hsource : z' ∘ (v⁻¹ : W) = z ∘ (w⁻¹ : W) := by
      funext r
      simp only [z', v, s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_self, Function.comp_apply]
    have h := HasActualCoordinateIntertwiner.comp hπ hϖ hq hT hS
    rw [hsource, htarget, mul_comm (-1 : ℂ), ← pow_succ, hlen] at h
    exact h

end Langlands.BaseChange.CyclicPrincipalSeriesActualWeylIntertwiner

namespace Langlands.BaseChange

open CyclicPrincipalSeriesActualWeylIntertwiner CyclicPrincipalSeriesWeylEigenvectors

/-- The normalized coordinate Weyl map on Iwahori fixed vectors comes from
an intertwining map on the whole induced representation. -/
def CyclicPrincipalSeriesActualWeylIntertwinerStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (_hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (b : ℂˣ) (_hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Fin (m + 1) → ℂˣ)
    (w : Equiv.Perm (Fin (m + 1))), RegularOnInversions b z w →
    HasActualCoordinateIntertwiner hπ hϖ hq b (z ∘ (w⁻¹ : Equiv.Perm (Fin (m + 1)))) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w)

theorem cyclicPrincipalSeriesActualWeylIntertwiner :
    CyclicPrincipalSeriesActualWeylIntertwinerStatement.{u} := by
  intro F _ _ _ _ _ _ m π hπ ϖ hϖ hord q hq μ _ hmass b hb z w hreg
  exact hasActualCoordinateIntertwiner_weyl hπ hϖ hq hord μ hmass b hb z w hreg

end Langlands.BaseChange

import Langlands.BaseChange.CyclicPrincipalSeriesWeylHeckeAction
import Langlands.BaseChange.CyclicSteinbergColumnInvariants

/-!
# Weyl coefficients of parahoric-fixed principal-series vectors

If a fixed vector is fixed by a compact subgroup containing an internal
simple permutation matrix, its simple double-coset operator acts by the
residue cardinality. The corresponding Weyl coefficients are constant
under the finite Weyl subgroup of the parahoric.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries Langlands.Hecke
open scoped Classical

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesParahoricInvariants

open CyclicFiniteHeckeCommutation CyclicIwahoriSimpleCosets
open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylHeckeAction CyclicSteinbergColumnInvariants

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) {z : Fin (m + 1) → ℂˣ}

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "I" => rotationParahoric hπ (BlockShape.singletons (m + 1))
local notation "I₀" => OpenSubgroup.toSubgroup I
local notation "Q" => (q : ℂ)

variable [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μG : Measure (GeneralLinear (m + 1) F)) [hμG : μG.IsHaarMeasure]

include hμG in
/-- Every fixed vector for a subgroup containing the Iwahori and the
adjacent permutation matrix has the simple eigenvalue \(q\). -/
theorem leftSimple_eq_smul_of_fixed {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    {K : Subgroup G} (hIK : I₀ ≤ K)
    (hs : GeneralLinear.permutation (m + 1) F (Equiv.swap i j) ∈ K)
    (f : fixedVectors (principalSeries hϖ m hq z) I₀)
    (hf : f.val ∈ fixedVectors (principalSeries hϖ m hq z) K) :
    leftSimple Q i j (normalizedEvaluateEquiv hπ hϖ hq z f) =
      Q • normalizedEvaluateEquiv hπ hϖ hq z f := by
  let t := GeneralLinear.permutation (m + 1) F (Equiv.swap i j)
  let χ := normalizedCharacter hϖ m hq z
  let ρ := principalSeries hϖ m hq z
  let E := normalizedEvaluateEquiv hπ hϖ hq z
  let hρ := principalSeries_smooth hϖ m hq z
  let hI := isCompact_rotationParahoric hπ (BlockShape.singletons (m + 1))
  let D := doubleCosetOperator I hI μG ρ hρ t
  let c : ℂ := μG.real (I : Set G)
  let J := conjIntersectionSubgroup I t
  let e : 𝓀[F] ≃ I ⧸ J := simpleCosetEquiv hπ hij
  let : Fintype 𝓀[F] := Fintype.ofFinite _
  let : Fintype (I ⧸ J) := Fintype.ofEquiv 𝓀[F] e
  have hc : c ≠ 0 := HeckeAlgebra.compactOpen_complex_mass_ne_zero μG I hI
  have hD : D f = Q • f := by
    apply Subtype.ext
    change integratedAction μG ρ hρ (c⁻¹ • TestFunction.doubleCosetIndicator I hI t) f.val =
      Q • f.val
    rw [map_smul, LinearMap.smul_apply,
      integratedAction_doubleCosetIndicator_of_mem_fixedVectors μG ρ hρ I hI t f.property]
    change c⁻¹ • (c • ∑ a : I ⧸ J, ρ ((a.out : I).val * t) f.val) = Q • f.val
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hterm (a : I ⧸ J) : ρ ((a.out : I).val * t) f.val = f.val :=
      hf ⟨_, mul_mem (hIK (a.out : I).property) hs⟩
    have hcard : Fintype.card (I ⧸ J) = q :=
      (Fintype.card_congr e).symm.trans (Nat.card_eq_fintype_card.symm.trans hq.symm)
    simp only [hterm, Finset.sum_const, Finset.card_univ, hcard, Nat.cast_smul_eq_nsmul]
  have hEq := leftSimple_eq_evaluate_doubleCoset hπ μG hij χ
    (fun b hb => normalizedCharacter_eq_one_of_integral hϖ m hq z b hb) f
  change leftSimple (Nat.card 𝓀[F] : ℂ) i j (E f) = E (D f) at hEq
  rw [← hq, hD, map_smul] at hEq
  exact hEq

include hμG in
/-- In the sign-normalized Weyl basis, a vector fixed by a subgroup
containing the internal simple permutations has coefficients constant
under the permutations preserving its blocks. -/
theorem WeylCoefficients_left_invariant (b : ℂˣ) (hb : (b : ℂ) ^ 2 = Q)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (block : Fin (m + 1) → ℕ) (hblock : Monotone block)
    {K : Subgroup G} (hIK : I₀ ≤ K)
    (hK : ∀ i j : Fin (m + 1), j.val = i.val + 1 → block i = block j →
      GeneralLinear.permutation (m + 1) F (Equiv.swap i j) ∈ K)
    (f : fixedVectors (principalSeries hϖ m hq z) I₀)
    (hf : f.val ∈ fixedVectors (principalSeries hϖ m hq z) K)
    (l : W) (hl : ∀ i, block (l i) = block i) (w : W) :
    let c := (weylEigenbasis b z hz hreg).repr (normalizedEvaluateEquiv hπ hϖ hq z f)
    c (l * w) = c w := by
  let y := normalizedEvaluateEquiv hπ hϖ hq z f
  let e := weylEigenbasis b z hz hreg
  let c : W → ℂ := e.repr y
  have hqgt : 1 < q := hq ▸ LocalField.residueCardinality_gt_one F
  have hq₀ : (b : ℂ) ^ 2 ≠ 1 := by rw [hb]; exact_mod_cast hqgt.ne'
  have hq₁ : Q + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
  apply left_invariant_of_adjacent hblock c _ l hl w
  intro i j hij hc
  have hne : i ≠ j := by omega
  have hEig := leftSimple_eq_smul_of_fixed hπ hϖ hq μG hij hIK (hK i j hij hc) f hf
  have hM : LinearMap.toMatrix e e (leftSimple Q i j) =
      CyclicSteinbergSimpleGenerator.simpleGenerator Q (fun k => (z k : ℂ)) i j := by
    simpa only [e, hb] using toMatrix_leftSimple_weylEigenbasis b z hz hreg hq₀ (hb ▸ hq₁) hij
  have hVec := LinearMap.toMatrix_mulVec_repr e e (leftSimple Q i j) y
  change leftSimple Q i j y = Q • y at hEig
  rw [hM, hEig, map_smul] at hVec
  exact (simpleGenerator_mulVec_eq_smul_iff Q (fun _ _ h => hz (Units.ext h)) hne hq₁ c).mp hVec

end Langlands.BaseChange.CyclicPrincipalSeriesParahoricInvariants

namespace Langlands.BaseChange

open CyclicPrincipalSeriesParahoricInvariants CyclicPrincipalSeriesIwahoriCoordinates
open CyclicPrincipalSeriesWeylEigenvectors

/-- Compact fixed vectors for a parahoric containing the internal simple
permutations have Weyl coefficients constant on left block Weyl orbits. -/
def CyclicPrincipalSeriesParahoricInvariantsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (b : ℂˣ) (_hb : (b : ℂ) ^ 2 = (q : ℂ)) (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (block : Fin (m + 1) → ℕ), Monotone block →
    ∀ K : Subgroup (GeneralLinear (m + 1) F),
    let I := (rotationParahoric hπ (BlockShape.singletons (m + 1))).toSubgroup
    I ≤ K →
    (∀ i j : Fin (m + 1), j.val = i.val + 1 → block i = block j →
      GeneralLinear.permutation (m + 1) F (Equiv.swap i j) ∈ K) →
    ∀ f : fixedVectors (principalSeries hϖ m hq z) I,
    f.val ∈ fixedVectors (principalSeries hϖ m hq z) K →
    ∀ l : Equiv.Perm (Fin (m + 1)), (∀ i, block (l i) = block i) → ∀ w,
    let c := (weylEigenbasis b z hz hreg).repr (normalizedEvaluateEquiv hπ hϖ hq z f)
    c (l * w) = c w

theorem cyclicPrincipalSeriesParahoricInvariants :
    CyclicPrincipalSeriesParahoricInvariantsStatement.{u} := by
  intro F _ _ _ _ m π hπ ϖ hϖ q hq z _ _ μG _ b hb hz hreg block hblock K I hIK hK f hf l hl w
  exact WeylCoefficients_left_invariant hπ hϖ hq μG b hb hz hreg block hblock hIK hK f hf l hl w

end Langlands.BaseChange

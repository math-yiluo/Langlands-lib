import Langlands.BaseChange.CyclicPrincipalSeriesActualBlockImage
import Langlands.BaseChange.CyclicPrincipalSeriesActualRowTwist
import Langlands.BaseChange.CyclicPrincipalSeriesParahoricInvariants
import Langlands.BaseChange.CyclicSteinbergRectangularParameters

/-!
# The row twist fixes the column-parahoric vectors

The block reversal image has decreasing row support in Weyl coordinates.
Column-parahoric fixed vectors in that image have left column-invariant
coefficients. The actual row twist therefore fixes those vectors.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicSteinbergColumnFixedRowTwist

open CyclicPrincipalSeriesActualBlockImage CyclicPrincipalSeriesActualRowTwist
open CyclicPrincipalSeriesBlockReversalImage CyclicPrincipalSeriesDetTwist
open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesParahoricInvariants
open CyclicPrincipalSeriesWeylEigenvectors CyclicSteinbergColumnInvariants
open CyclicSteinbergRectangularParameters CyclicSteinbergParameters CyclicSteinbergWeylSupport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m r d : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)
  {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q)

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "I" => OpenSubgroup.toSubgroup (rotationParahoric hπ (BlockShape.singletons (m + 1)))

private theorem rowShift_permuteRows :
    permuteRows d (finRotate r)⁻¹ = rowRotation r d := by
  apply Equiv.ext
  intro i
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  apply (permuteRows d (finRotate r)).injective
  simp only [permuteRows_apply, rowRotation, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

variable [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
  (μG : Measure (GeneralLinear (m + 1) F)) [hμG : μG.IsHaarMeasure]

include hμG in
private theorem rowShift_fixes_column (h : m + 1 = r * d) (hr : 0 < r)
    (b : ℂˣ) (hb : (b : ℂ) ^ 2 = (q : ℂ)) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (R : Module.End ℂ (W → ℂ))
    (hR : ∀ w, R (weylEigenbasis b z hz hreg w) =
      weylEigenbasis b z hz hreg (w * rectangularRotation h))
    (f : fixedVectors (principalSeries hϖ m hq z) I)
    (hf : f.val ∈ fixedVectors (principalSeries hϖ m hq z)
      (rotationParahoric hπ (columnShape h hr)).toSubgroup)
    (hspan : normalizedEvaluateEquiv hπ hϖ hq z f ∈
      Submodule.span ℂ (weylEigenbasis b z hz hreg '' {w | DecreasesInRows (fun i => i.val / d) w})) :
    R (normalizedEvaluateEquiv hπ hϖ hq z f) = normalizedEvaluateEquiv hπ hϖ hq z f := by
  let e := weylEigenbasis b z hz hreg
  let y := normalizedEvaluateEquiv hπ hϖ hq z f
  let c : W → ℂ := e.repr y
  let M := rankPermutation h
  let cGrid (p : Equiv.Perm (Fin (r * d))) := c (M.symm p)
  have hrow (w : W) (hw : c w ≠ 0) : DecreasesInRows (fun i => i.val / d) w := by
    by_contra hn
    let L := (Finsupp.lapply w).comp e.repr.toLinearMap
    have hL : Submodule.span ℂ (e '' {w | DecreasesInRows (fun i => i.val / d) w}) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro x ⟨p, hp, rfl⟩
      have hne : w ≠ p := fun he => hn (he.symm ▸ hp)
      simp [L, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne]
    exact hw (hL hspan)
  have hGrid (p : Equiv.Perm (Fin (r * d))) (hp : cGrid p ≠ 0) (a : Fin r) :
      StrictAnti fun k : Fin d => p (finProdFinEquiv (a, k)) := by
    intro k l hkl
    let i := (finCongr h).symm (finProdFinEquiv (a, k))
    let j := (finCongr h).symm (finProdFinEquiv (a, l))
    have hi : finCongr h i = finProdFinEquiv (a, k) := Equiv.apply_symm_apply _ _
    have hj : finCongr h j = finProdFinEquiv (a, l) := Equiv.apply_symm_apply _ _
    have hij : i < j := by
      change finCongr h i < finCongr h j
      rw [hi, hj]
      change k.val + d * a.val < l.val + d * a.val
      omega
    have hijrow : i.val / d = j.val / d := by
      change (finCongr h i).val / d = (finCongr h j).val / d
      rw [hi, hj, ← rowNumber_eq_div, ← rowNumber_eq_div, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hdec := hrow (M.symm p) hp hij hijrow
    change finCongr h (M.symm p j) < finCongr h (M.symm p i) at hdec
    rw [← rankPermutation_apply h (M.symm p) j, ← rankPermutation_apply h (M.symm p) i,
      MulEquiv.apply_symm_apply, hj, hi] at hdec
    exact hdec
  have hleft (l : Equiv.Perm (Fin (r * d))) (hl : l ∈ columnWeylSubgroup r d)
      (p : Equiv.Perm (Fin (r * d))) : cGrid (l * p) = cGrid p := by
    have hpres (i : Fin (m + 1)) : (M.symm l i).val / r = i.val / r := by
      change (finCongr h (M.symm l i)).val / r = (finCongr h i).val / r
      rw [← rankPermutation_apply, MulEquiv.apply_symm_apply]
      have he := congrArg Fin.val (hl (finCongr h i))
      rwa [columnNumber_eq_div, columnNumber_eq_div] at he
    have hIntern (i j : Fin (m + 1)) (_hij : j.val = i.val + 1) (hij' : i.val / r = j.val / r) :
        GeneralLinear.permutation (m + 1) F (Equiv.swap i j) ∈ rotationParahoric hπ (columnShape h hr) := by
      apply permutation_mem_columnParahoric hπ h hr
      intro k
      rw [Equiv.swap_apply_def]
      split_ifs with hi hj
      · simpa only [hi] using hij'.symm
      · simpa only [hj] using hij'
      · rfl
    change c (M.symm (l * p)) = c (M.symm p)
    rw [map_mul]
    exact WeylCoefficients_left_invariant hπ hϖ hq μG b hb hz hreg _
      (fun _ _ hij => Nat.div_le_div_right hij)
      (iwahori_le_columnParahoric hπ h hr) hIntern f hf (M.symm l) hpres (M.symm p)
  have hinv (w : W) : c (w * rectangularRotation h) = c w := by
    have he := right_rowPermutation_invariant cGrid hGrid hleft ((finRotate r)⁻¹) (M w)
    rw [rowShift_permuteRows] at he
    simpa only [cGrid, map_mul, M, MulEquiv.symm_apply_apply, rectangularRotation] using he
  have hsum : ∑ w, c w • e w = y := by simpa only [c] using e.sum_repr y
  have hRe (w : W) : R (e w) = e (w * rectangularRotation h) := hR w
  change R y = y
  calc
    R y = ∑ w, c w • e (w * rectangularRotation h) := by
      conv_lhs => rw [← hsum]
      simp only [map_sum, map_smul, hRe]
    _ = ∑ w, c w • e w := by
      apply Fintype.sum_equiv (Equiv.mulRight (rectangularRotation h))
      intro w
      change c w • e (w * rectangularRotation h) = c (w * rectangularRotation h) • e (w * rectangularRotation h)
      rw [hinv]
    _ = y := hsum

/-- The two actual maps have the decreasing reversal image and the prescribed
normalized row shift in Iwahori coordinates. -/
def IsRectangularColumnModel (h : m + 1 = r * d) (z : Z) (ζ : ℂˣ)
    (S : (principalSeries hϖ m hq (z ∘ ((rectangularReversal h)⁻¹ : W))).IntertwiningMap
      (principalSeries hϖ m hq z))
    (A : (twist (detCharacter (m := m) hϖ ζ).toMonoidHom (principalSeries hϖ m hq z)).IntertwiningMap
      (principalSeries hϖ m hq z)) : Prop :=
  let b := sqrtResidueUnit hq
  let V := principalSeries hϖ m hq z
  let E := normalizedEvaluateEquiv hπ hϖ hq z
  S ≠ 0 ∧ (∃ x ∈ S.range.toSubmodule, A x ≠ 0) ∧
    ∃ (hz : Function.Injective z)
      (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
      (R : Module.End ℂ (W → ℂ)),
      let e := weylEigenbasis b z hz hreg
      (∀ f : fixedVectors V I,
        f.val ∈ S.range.toSubmodule ↔ E f ∈
          Submodule.span ℂ (e '' {w | DecreasesInRows (fun i => i.val / d) w})) ∧
      (∀ f : fixedVectors V I, E (fixedVectorsMap A I (fixedTwistSource hϖ hπ hq z ζ f)) = R (E f)) ∧
      ∀ w, R (e w) = e (w * rectangularRotation h)

/-- The normalized row shift fixes the column-parahoric vectors of the
nonzero block reversal image. -/
def HasColumnFixedTwist (h : m + 1 = r * d) (hr : 0 < r) (z : Z) (ζ : ℂˣ) : Prop :=
  let V := principalSeries hϖ m hq z
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  ∃ (S : (principalSeries hϖ m hq (z ∘ ((rectangularReversal h)⁻¹ : W))).IntertwiningMap V)
    (A : (twist η V).IntertwiningMap V),
    IsRectangularColumnModel hπ hϖ hq h z ζ S A ∧ ∀ x : PrincipalSeries hϖ m hq z,
      x ∈ S.range.toSubmodule →
      x ∈ fixedVectors V (rotationParahoric hπ (columnShape h hr)).toSubgroup → A x = x

variable [MeasurableSpace F] [BorelSpace F]
  (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
  (hmass : μ.real (𝒪[F] : Set F) = 1)

include hord hmass hμG in
theorem hasColumnFixedTwist (h : m + 1 = r * d) (hr : 0 < r) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    HasColumnFixedTwist hπ hϖ hq h hr
      (rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ) ζ := by
  have hqgt : 1 < q := hq ▸ LocalField.residueCardinality_gt_one F
  have hqR : (1 : ℝ) < q := by exact_mod_cast hqgt
  let b := sqrtResidueUnit hq
  let z := rectangularParameters h q scale (zero_lt_one.trans hqR) hs ζ
  let row (i : Fin (m + 1)) := i.val / d
  have hb : (b : ℂ) ^ 2 = (q : ℂ) := by
    rw [show (b : ℂ) = (sqrtResidueUnit hq : ℂ) from rfl, sqrtResidueUnit_val, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  have hz : Function.Injective z := rectangularParameters_injective h hqR hs hζ
  have hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ) := by
    intro i j hij
    simpa only [z, hb, Complex.ofReal_natCast] using rectangularParameters_regular h hqR hs hζ hij
  have hwall : ∀ i j, j.val = i.val + 1 → row i = row j →
      (z j : ℂ) = (b : ℂ) ^ 2 * (z i : ℂ) := by
    intro i j hij hr'
    simpa only [z, hb, Complex.ofReal_natCast] using rectangularParameters_consecutive h hqR hs hζ hij hr'
  obtain ⟨S, hS⟩ := hasActualBlockImage hπ hϖ hq hord μ hmass b hb z hz hreg row
    (fun _ _ hij => Nat.div_le_div_right hij) hwall (rectangularReversal h)
    (fun _ _ hij he => rectangularReversal_decreasing h hij he) (rectangularReversal_preserves_rows h)
  obtain ⟨A, R, hA, hR⟩ := hasActualRowTwist hπ hϖ hq hord μ hmass b hb z hz hreg
    (rectangularRotation h) ζ (rectangularParameters_shift h (zero_lt_one.trans hqR) hs hζ)
  let E := normalizedEvaluateEquiv hπ hϖ hq z
  let e := weylEigenbasis b z hz hreg
  let v := rectangularReversal h
  let f := E.symm (e v)
  have hspan : E f ∈ Submodule.span ℂ (e '' {w | DecreasesInRows row w}) := by
    rw [E.apply_symm_apply]
    exact Submodule.subset_span ⟨v, fun _ _ hij he => rectangularReversal_decreasing h hij he, rfl⟩
  have hfS := (hS f).mpr hspan
  refine ⟨S, A, ⟨?_, ⟨f.val, hfS, ?_⟩, hz, hreg, R, hS, hA, hR⟩, ?_⟩
  · intro hzero
    obtain ⟨x, hx⟩ := hfS
    rw [hzero] at hx
    have hf : f = 0 := Subtype.ext hx.symm
    apply e.ne_zero v
    rw [← E.apply_symm_apply (e v), show E.symm (e v) = 0 from hf, LinearEquiv.map_zero]
  · intro hzero
    have hg : fixedVectorsMap A I (fixedTwistSource hϖ hπ hq z ζ f) = 0 := Subtype.ext hzero
    have he := hA f
    change E (fixedVectorsMap A I (fixedTwistSource hϖ hπ hq z ζ f)) = R (E f) at he
    rw [hg, LinearEquiv.map_zero, E.apply_symm_apply, hR] at he
    exact e.ne_zero (v * rectangularRotation h) he.symm
  · intro x hx hxP
    let f : fixedVectors (principalSeries hϖ m hq z) I :=
      ⟨x, fun k => hxP ⟨k.val, iwahori_le_columnParahoric hπ h hr k.property⟩⟩
    have hspan := (hS f).mp hx
    have he := rowShift_fixes_column hπ hϖ hq μG h hr b hb z hz hreg R hR f hxP hspan
    rw [← hA f] at he
    exact congrArg Subtype.val ((normalizedEvaluateEquiv hπ hϖ hq z).injective he)

end Langlands.BaseChange.CyclicSteinbergColumnFixedRowTwist

namespace Langlands.BaseChange

open CyclicSteinbergRectangularParameters CyclicSteinbergColumnFixedRowTwist

/-- For the V.5 rectangular parameters, the actual row-shift intertwiner
fixes every vector in the block reversal image fixed by the column
parahoric. -/
def CyclicSteinbergColumnFixedRowTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace F] [BorelSpace F] (m r d : ℕ) {π : 𝒪[F]} (hπ : Irreducible π)
    {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (_hord : FML.ord F (ϖ : F) = 1)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q)
    [MeasurableSpace (GeneralLinear (m + 1) F)] [BorelSpace (GeneralLinear (m + 1) F)]
    (μG : Measure (GeneralLinear (m + 1) F)) [μG.IsHaarMeasure]
    (μ : Measure F) [μ.IsAddHaarMeasure] (_hmass : μ.real (𝒪[F] : Set F) = 1)
    (h : m + 1 = r * d) (hr : 0 < r) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ), IsPrimitiveRoot (ζ : ℂ) r →
    HasColumnFixedTwist hπ hϖ hq h hr
      (rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ) ζ

theorem cyclicSteinbergColumnFixedRowTwist : CyclicSteinbergColumnFixedRowTwistStatement.{u} := by
  intro F _ _ _ _ _ _ m r d π hπ ϖ hϖ hord q hq _ _ μG _ μ _ hmass h hr scale hs ζ hζ
  exact hasColumnFixedTwist hπ hϖ hq μG hord μ hmass h hr scale hs ζ hζ

end Langlands.BaseChange

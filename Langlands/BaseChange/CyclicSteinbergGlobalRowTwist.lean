import Langlands.BaseChange.CyclicPrincipalSeriesActualWeylIntertwiner
import Langlands.BaseChange.CyclicPrincipalSeriesHom
import Langlands.BaseChange.CyclicPrincipalSeriesDetTwist
import Langlands.BaseChange.CyclicSteinbergRectangularParameters

/-! # The row intertwiner preserves the block reversal image -/

noncomputable section

namespace Langlands.BaseChange.CyclicSteinbergGlobalRowTwist

open GeneralLinear ValuativeRel MeasureTheory Unramified
open CyclicSteinbergRectangularParameters CyclicSteinbergParameters CyclicSteinbergWeylSupport
open CyclicPrincipalSeriesActualWeylIntertwiner CyclicPrincipalSeriesDetTwist
open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylIntertwiner CyclicPrincipalSeriesBlockReversalImage
open CyclicPrincipalSeriesTorusCoordinates (coordinateVector)
open Conductor.UnramifiedPrincipalSeries (principalSeries IsResidueCardinality sqrtResidueUnit
  sqrtResidueUnit_val PrincipalSeries)

universe u

section RectangularIndex

variable {n r d : ℕ}

private def index (h : n = r * d) (i : Fin r) (j : Fin d) : Fin n :=
  (finCongr h).symm (finProdFinEquiv (i, j))

private theorem index_surjective (h : n = r * d) (x : Fin n) :
    ∃ i j, x = index h i j := by
  obtain ⟨⟨i, j⟩, hij⟩ := finProdFinEquiv.surjective (finCongr h x)
  exact ⟨i, j, (finCongr h).injective (by simpa only [index, Equiv.apply_symm_apply] using hij.symm)⟩

private theorem reversal_index (h : n = r * d) (i : Fin r) (j : Fin d) :
    rectangularReversal h (index h i j) = index h i j.rev := by
  apply (finCongr h).injective
  rw [rectangularReversal_apply]
  simp only [index, Equiv.apply_symm_apply, reverseRows_apply]

private theorem reversal_inv_index (h : n = r * d) (i : Fin r) (j : Fin d) :
    (rectangularReversal h)⁻¹ (index h i j) = index h i j.rev := by
  apply (rectangularReversal h).injective
  change (rectangularReversal h) ((rectangularReversal h).symm (index h i j)) = _
  rw [Equiv.apply_symm_apply, reversal_index, Fin.rev_rev]

private theorem rotation_inv_index (h : n = r * d) (i : Fin r) (j : Fin d) :
    (rectangularRotation h)⁻¹ (index h i j) = index h (finRotate r i) j := by
  apply (finCongr h).injective
  rw [rectangularRotation_inv_apply, rowRotation, inv_inv]
  simp only [index, Equiv.apply_symm_apply, permuteRows_apply]

private theorem rotation_index (h : n = r * d) (i : Fin r) (j : Fin d) :
    rectangularRotation h (index h i j) = index h ((finRotate r).symm i) j := by
  apply (rectangularRotation h).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (rectangularRotation h)⁻¹ _
  rw [rotation_inv_index, Equiv.apply_symm_apply]

private theorem reversal_inv_rotation_inv (h : n = r * d) (i : Fin n) :
    (rectangularReversal h)⁻¹ ((rectangularRotation h)⁻¹ i) =
      (rectangularRotation h)⁻¹ ((rectangularReversal h)⁻¹ i) := by
  obtain ⟨a, k, rfl⟩ := index_surjective h i
  simp only [rotation_inv_index, reversal_inv_index]

private theorem rotation_inv_shift_reversed (h : n = r * d) {q scale : ℝ} (hq : 0 < q)
    (hs : 0 < scale) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    let x := rectangularParameters h q scale hq hs ζ ∘ ((rectangularReversal h)⁻¹ : Equiv.Perm (Fin n))
    x ∘ ((rectangularRotation h)⁻¹ : Equiv.Perm (Fin n)) = fun i => ζ * x i := by
  intro x
  funext i
  change rectangularParameters h q scale hq hs ζ ((rectangularReversal h)⁻¹ ((rectangularRotation h)⁻¹ i)) = _
  rw [reversal_inv_rotation_inv, rectangularParameters_shift h hq hs hζ]
  rfl

private theorem regularOnInversions_rotation_reversed {m : ℕ} (h : m + 1 = r * d)
    {q scale : ℝ} (hq : 1 < q) (hs : 0 < scale) {ζ b : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r)
    (hb : (b : ℂ) ^ 2 = (q : ℂ)) :
    RegularOnInversions b
      (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ ∘
        ((rectangularReversal h)⁻¹ : Equiv.Perm (Fin (m + 1))))
      (rectangularRotation h) := by
  intro i j hij hflip he
  obtain ⟨a, k, rfl⟩ := index_surjective h i
  obtain ⟨a', k', rfl⟩ := index_surjective h j
  simp only [Function.comp_apply, hb, reversal_inv_index] at he
  change parameter q scale (ζ : ℂ) (finCongr h (index h a k.rev)) =
    (q : ℂ) * parameter q scale (ζ : ℂ) (finCongr h (index h a' k'.rev)) at he
  simp only [index, Equiv.apply_symm_apply] at he
  have hrow := ((parameter_eq_q_mul_iff hq hs hζ _ _).mp he).1
  simp only [Equiv.symm_apply_apply] at hrow
  subst a'
  rw [rotation_index, rotation_index] at hflip
  change k.val + d * a.val < k'.val + d * a.val at hij
  change k'.val + d * ((finRotate r).symm a).val < k.val + d * ((finRotate r).symm a).val at hflip
  omega

end RectangularIndex

section ActualMaps

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {m r d : ℕ} {π : 𝒪[F.Carrier]} (hπ : Irreducible π)
  {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)

local notation "G" => GeneralLinear (m + 1) F.Carrier
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "I" => OpenSubgroup.toSubgroup (rotationParahoric hπ (BlockShape.singletons (m + 1)))

private theorem comp_ne_zero_of_coordinates {b : ℂˣ} {x y z : Z} {c c' : ℂ}
    (S : (principalSeries hϖ m hq y).IntertwiningMap (principalSeries hϖ m hq z))
    (B : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq y))
    (R T : Module.End ℂ (W → ℂ))
    (hR : IsCoordinateIntertwiner b y z c R) (hT : IsCoordinateIntertwiner b x y c' T)
    (hS : ∀ f : fixedVectors (principalSeries hϖ m hq y) I,
      normalizedEvaluateEquiv hπ hϖ hq z (fixedVectorsMap S I f) =
        R (normalizedEvaluateEquiv hπ hϖ hq y f))
    (hB : ∀ f : fixedVectors (principalSeries hϖ m hq x) I,
      normalizedEvaluateEquiv hπ hϖ hq y (fixedVectorsMap B I f) =
        T (normalizedEvaluateEquiv hπ hϖ hq x f))
    (hc : c ≠ 0) (hc' : c' ≠ 0) : S.comp B ≠ 0 := by
  intro hzero
  let E := normalizedEvaluateEquiv hπ hϖ hq x
  let f := E.symm (coordinateVector (1 : W))
  have he : normalizedEvaluateEquiv hπ hϖ hq z (fixedVectorsMap (S.comp B) I f) =
      R (T (coordinateVector (1 : W))) := by
    rw [fixedVectorsMap_comp, LinearMap.comp_apply, hS, hB]
    exact congrArg (fun x => R (T x)) (E.apply_symm_apply _)
  have hz : fixedVectorsMap (S.comp B) I f = 0 :=
    Subtype.ext (DFunLike.congr_fun hzero f.val)
  have hsign := congrArg signEvaluation he
  rw [hz, LinearEquiv.map_zero, map_zero,
    hR.sign_evaluation, hT.sign_evaluation, signEvaluation_coordinateVector_one, mul_one] at hsign
  exact mul_ne_zero hc hc' hsign.symm

private theorem twist_mapsTo_range {x z : Z} (ζ : ℂˣ)
    (w : W) (hw : z = (fun i => ζ * x i) ∘ w) (hx : Function.Injective x)
    (S : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq z))
    (B : (principalSeries hϖ m hq (fun i => ζ * x i)).IntertwiningMap (principalSeries hϖ m hq x))
    (hB : S.comp B ≠ 0)
    (A : (twist (detCharacter (m := m) hϖ ζ).toMonoidHom (principalSeries hϖ m hq z)).IntertwiningMap
      (principalSeries hϖ m hq z)) : Set.MapsTo A S.range.toSubmodule S.range.toSubmodule := by
  let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
  obtain ⟨D, -⟩ := exists_detTwistEquiv hϖ hq x ζ
  let Q := S.comp B
  let P := (A.comp (twistIntertwining η S)).comp D.symm.toIntertwiningMap
  have hinj : Function.Injective (fun i => ζ * x i) := fun _ _ h => hx (mul_left_cancel h)
  have hmul : ∃ c : ℂ, P = c • Q := by
    subst z
    exact CyclicPrincipalSeriesHom.scalarPrincipalSeries_exists_smul_eq F hϖ hq _ hinj w Q P hB
  obtain ⟨c, hc⟩ := hmul
  rintro _ ⟨v, rfl⟩
  refine ⟨c • B (D v), ?_⟩
  have he := DFunLike.congr_fun hc (D v)
  change A (S (D.symm (D v))) = c • S (B (D v)) at he
  rw [D.symm_apply_apply] at he
  rw [map_smul]
  exact he.symm

private theorem proportional_of_permuted_tuples {x y : Z} (w : W) (hy : y = x ∘ w)
    (hx : Function.Injective x)
    (S U : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq y)) (hS : S ≠ 0) :
    ∃ c : ℂ, U = c • S := by
  subst y
  exact CyclicPrincipalSeriesHom.scalarPrincipalSeries_exists_smul_eq F hϖ hq x hx w S U hS

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  (hord : FML.ord F.Carrier (ϖ : F.Carrier) = 1) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
  (hmass : μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1)

include hπ hord hmass in
set_option backward.isDefEq.respectTransparency false in
/-- The image of any nonzero rectangular reversal is stable under every
ambient intertwiner from the determinant twist associated to its row rotation. -/
theorem rectangular_reversal_mapsTo (h : m + 1 = r * d) (scale : ℝ) (hs : 0 < scale)
    (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    let z := rectangularParameters h q scale (by
      exact_mod_cast Conductor.UnramifiedPrincipalSeries.residueCardinality_pos hq) hs ζ
    let x := z ∘ ((rectangularReversal h)⁻¹ : W)
    let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
    ∀ (S : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq z)), S ≠ 0 →
    ∀ (A : (twist η (principalSeries hϖ m hq z)).IntertwiningMap (principalSeries hϖ m hq z)),
      Set.MapsTo A S.range.toSubmodule S.range.toSubmodule := by
  intro z x η S hS A
  let b := sqrtResidueUnit hq
  let v := rectangularReversal h
  let a := rectangularRotation h
  have hqgt : 1 < q := by
    change q = LocalField.residueCardinality F.Carrier at hq
    rw [hq]
    exact LocalField.residueCardinality_gt_one F.Carrier
  have hqR : (1 : ℝ) < q := by exact_mod_cast hqgt
  have hb : (b : ℂ) ^ 2 = (q : ℂ) := by
    rw [show (b : ℂ) = (sqrtResidueUnit hq : ℂ) from rfl, sqrtResidueUnit_val, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
  have hz : Function.Injective z := rectangularParameters_injective h hqR hs hζ
  have hx : Function.Injective x := hz.comp (Equiv.injective v.symm)
  have hreg : RegularOnInversions b z v := by
    intro i j hij _
    rw [hb]
    simpa only [Complex.ofReal_natCast] using rectangularParameters_regular h hqR hs hζ hij
  have hxreg : RegularOnInversions b x a := regularOnInversions_rotation_reversed h hqR hs hζ hb
  have hshift : x ∘ (a⁻¹ : W) = fun i => ζ * x i :=
    rotation_inv_shift_reversed h (zero_lt_one.trans hqR) hs hζ
  have E := hasActualCoordinateIntertwiner_weyl hπ hϖ hq hord μ hmass b hb x a hxreg
  rw [hshift] at E
  obtain ⟨B, T, hT, hB⟩ := E
  obtain ⟨U, R, hR, hU⟩ :=
    hasActualCoordinateIntertwiner_weyl hπ hϖ hq hord μ hmass b hb z v hreg
  have hUB := comp_ne_zero_of_coordinates F hπ hϖ hq U B R T hR hT hU hB
    (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hzv : z = x ∘ v := by
    funext i
    exact (congrArg z (v.symm_apply_apply i)).symm
  obtain ⟨c, hc⟩ := proportional_of_permuted_tuples F hϖ hq v hzv hx S U hS
  have hSB : S.comp B ≠ 0 := by
    intro he
    apply hUB
    rw [hc]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change c • (S.comp B) f = 0
    rw [he]
    simp
  have hza : z = (fun i => ζ * x i) ∘ (a * v : W) := by
    rw [← hshift, hzv]
    funext i
    change x (v i) = x (a.symm (a (v i)))
    rw [Equiv.symm_apply_apply]
  exact twist_mapsTo_range F hϖ hq ζ (a * v) hza hx S B hSB A

end ActualMaps

end Langlands.BaseChange.CyclicSteinbergGlobalRowTwist

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified
open CyclicSteinbergRectangularParameters CyclicPrincipalSeriesDetTwist
open Conductor.UnramifiedPrincipalSeries (principalSeries IsResidueCardinality residueCardinality_pos)

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

/-- Every ambient determinant-twist intertwiner preserves the image of a
nonzero rectangular reversal over a p-adic field. -/
def CyclicSteinbergGlobalRowTwistStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    {m r d : ℕ} {π : 𝒪[F.Carrier]} (_hπ : Irreducible π)
    {ϖ : F.Carrierˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F.Carrier) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F.Carrier) q)
    (_hord : FML.ord F.Carrier (ϖ : F.Carrier) = 1) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (_hmass : μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1)
    (h : m + 1 = r * d) (scale : ℝ) (hs : 0 < scale) (ζ : ℂˣ) (_hζ : IsPrimitiveRoot (ζ : ℂ) r),
    let z := rectangularParameters h q scale (by exact_mod_cast residueCardinality_pos hq) hs ζ
    let x := z ∘ ((rectangularReversal h)⁻¹ : Equiv.Perm (Fin (m + 1)))
    let η := (detCharacter (m := m) hϖ ζ).toMonoidHom
    ∀ (S : (principalSeries hϖ m hq x).IntertwiningMap (principalSeries hϖ m hq z)), S ≠ 0 →
    ∀ (A : (twist η (principalSeries hϖ m hq z)).IntertwiningMap (principalSeries hϖ m hq z)),
      Set.MapsTo A S.range.toSubmodule S.range.toSubmodule

theorem cyclicSteinbergGlobalRowTwist : CyclicSteinbergGlobalRowTwistStatement.{u} := by
  intro p hp F mF bF m r d π hπ ϖ hϖ q hq hord μ hμ hmass h scale hs ζ hζ
  exact CyclicSteinbergGlobalRowTwist.rectangular_reversal_mapsTo F hπ hϖ hq hord μ hmass h scale hs ζ hζ

end Langlands.BaseChange

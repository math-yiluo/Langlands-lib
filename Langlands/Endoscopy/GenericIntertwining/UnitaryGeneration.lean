import Langlands.Endoscopy.GenericIntertwining.ClassicalReversal
import Langlands.Endoscopy.GenericIntertwining.UnitaryCentralScalarProof
import Langlands.Endoscopy.Classical.UnitaryIwasawaProof
import Langlands.Endoscopy.Classical.TitsUnitaryProof
import Langlands.LocalFactor.BrauerKernel.RamifiedTwist

/-! # Generation for quasi-split unitary Levis -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open SelfDualBlocks QuasiSplitUnitary Shimura.KottwitzDual ValuativeRel
open Aubert.General NormalizedIntertwining.Unnormalized
open SplitBC (Family Index size blockPos middlePos cutLabel cutLabel_monotone cutLabel_isSelfDual)
open EvenOrthogonal (Cuts)
open EvenOrthogonal.MatrixModel (allCuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : Family) {n : ℕ}

namespace compactSpan

omit [IsScalarTower (Padic p) F.Carrier E.Carrier] in
theorem unitary_pair (t : points F E b n)
    (ht : IsBlockDiagonal (cutLabel b (allCuts n)) t.val.val) (i : Index b n) :
    t.val.val i i * conjugation F E (t.val.val i.rev i.rev) = 1 := by
  let J := signedAntidiagonal (size b n) E.Carrier
  have h : t.val.val.transpose * J * (t.val.val.map (conjugation F E)) = J :=
    (mem_groupOf (conjugation F E) t.val).mp t.property
  rw [diagonal_allCuts ht, Matrix.diagonal_transpose, Matrix.diagonal_map (map_zero _)] at h
  have e := congrArg (fun A : SplitBC.Mat b n E.Carrier => A i i.rev) h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diag_apply] at e
  have hJ : J i i.rev ≠ 0 := by simp [J, signedAntidiagonal]
  apply mul_right_cancel₀ hJ
  rw [one_mul, mul_right_comm]
  exact e

theorem normOne_integral {x : E.Carrier} (h : x * conjugation F E x = 1) :
    x ∈ (valuation E.Carrier).integer := by
  change valuation E.Carrier x ≤ 1
  by_contra hn
  have hi : valuation E.Carrier x⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hn))
  have hc := valuation_conjugation_le_one F E hi
  rw [map_inv₀, inv_eq_of_mul_eq_one_left h] at hc
  exact hn hc

private theorem integral_reversal (t w : points F E b n)
    (ht : t ∈ (standardParabolic F E b (allCuts n)).M)
    (hw : IsReversing (cutLabel b (allCuts n)) w.val)
    (hk : w ∈ integralModel F E b n) (i j : Index b n) :
    (t * w * t).val.val i j ∈ (valuation E.Carrier).integer := by
  have hd := (mem_levi F E b (allCuts n) t).mp ht
  change (t.val.val * w.val.val * t.val.val) i j ∈ _
  rw [pairedDiagonal_mul hd hw.1, pairedDiagonal, Matrix.diagonal_mul]
  refine mul_mem (normOne_integral F E ?_) (hk.1 i j)
  have hr := unitary_pair F E b t hd i.rev
  rw [Fin.rev_rev] at hr
  rw [map_mul, mul_comm (conjugation F E _), mul_mul_mul_comm,
    unitary_pair F E b t hd i, hr, one_mul]

theorem unitary (n : ℕ) : compactSpan (points F E b n) = ⊤ := by
  let c := allCuts n
  obtain ⟨K, hi⟩ := unitaryIwasawa F E b n c
  refine compactSpan.iwasawa (standardParabolic F E b c) hi.compact hi.iwasawa ?_ ?_
  · exact isLimitOfCompactSubgroups_subgroupOf _ _ (isClosed_points F E b n)
      (unipotentSubgroup_isLimitOfCompactSubgroups E (shape (cutLabel b c)))
  intro t ht
  let w := (jacquetCell F E b c).long
  have hw : IsReversing (cutLabel b c) w.val :=
    long_isReversing E _ (cutLabel_monotone c) (cutLabel_isSelfDual c)
  have hk : w ∈ integralModel F E b n := long_mem_integralModel F E b c
  apply of_reversal (isCompact_integralModel F E b n) hk
  refine ⟨integral_reversal F E b t w ht hw hk, ?_⟩
  change ∀ i j, ((t * w * t)⁻¹).val.val i j ∈ (valuation E.Carrier).integer
  rw [mul_inv_rev, mul_inv_rev, ← mul_assoc]
  exact integral_reversal F E b t⁻¹ w⁻¹ ((standardParabolic F E b c).M.inv_mem ht) hw.inv
    ((integralModel F E b n).inv_mem hk)

end compactSpan

namespace TorusGeneration
open ClassicalTits CentralBlocks SplitBC.LeviBlocks LocalFactor.PadicAbelian
open scoped Classical
open private UnitaryBlocks.at_block UnitaryBlocks.at_middle from
  Langlands.Endoscopy.GenericIntertwining.UnitaryCentralScalarProof

variable (c : Cuts n)

/-- The split central cocharacter of one unitary Levi block, based at its first slot. -/
def unitaryAxis (k : c.ends) : (Unitary.level b c).splitCenter :=
  ⟨block _ (blockPos b c k ⟨0, c.width_pos k⟩), block_mem _ _⟩

theorem read_unitary (k : c.ends) (π : F.Carrierˣ) :
    let a := Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom π
    (Unitary.frame F E b n).read (standardLeviEquiv F E b c
      (Pi.mulSingle k (GeneralLinear.scalar a), 1)).val =
        torus .linear E.Carrier (unitaryAxis b c k).val a := by
  intro a
  let h := (Unitary.geometry F E b n c).1
  let x := unitaryAxis b c k
  let m := Frame.eval h x π
  have hm := (Frame.represents_eval h x).1 π
  have he (j d : Index b n) : m.val.val.val j d = if j = d then
      a.val ^ block (Unitary.level b c) (blockPos b c k ⟨0, c.width_pos k⟩) j else 0 := by
    change (Unitary.frame F E b n).read (Frame.eval h x π).val j d = _
    rw [hm]
    change (if j = d then a.val ^ exponent .linear x.val j else 0) = _
    have hj : exponent .linear x.val j = x.val j := dite_eq_left j.isLt
    rw [hj]
    rfl
  let e := standardLeviEquiv F E b c
  have hs : e.symm m = (Pi.mulSingle k (GeneralLinear.scalar a), 1) := by
    apply Prod.ext
    · funext l
      apply Units.ext
      ext j t
      change m.val.val.val (blockPos b c l j) (blockPos b c l t) =
        ((Pi.mulSingle k (GeneralLinear.scalar a) : c.Blocks E.Carrier) l).val j t
      simp only [he, (blockPos_injective' (b := b) c l).eq_iff, UnitaryBlocks.at_block]
      by_cases hl : l = k
      · subst l
        simp [GeneralLinear.scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
      · simp [hl, Matrix.one_apply]
    · apply Subtype.ext
      apply Units.ext
      ext j t
      change m.val.val.val (middlePos b c j) (middlePos b c t) =
        (1 : SplitBC.Mat b (n - c.last) E.Carrier) j t
      simp only [he, (middlePos_injective (b := b) c).eq_iff, UnitaryBlocks.at_middle,
        zpow_zero, Matrix.one_apply]
  change (Unitary.frame F E b n).read (e _).val = _
  rw [← hs, e.apply_symm_apply]
  exact hm

theorem unitary (π : F.Carrierˣ) (hp : 0 < F.canonicalTopologicalData.ord π) :
    TorusGeneration (Unitary.frame F E b n) (Unitary.level b c) (standardParabolic F E b c).M
      (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom π) := by
  let T := F.canonicalTopologicalData
  let S := E.canonicalTopologicalData
  have ha : 0 < S.ord (algebraMap F.Carrier E.Carrier π.val) := by
    rw [T.ord_algebraMap_eq_mul S _ (uniformizerUnit_ord T)]
    exact mul_pos (T.ord_algebraMap_pos S _ (uniformizerUnit_ord T)) hp
  exact residual (r := c.width) E (standardLeviEquiv F E b c)
    (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom π) ha
    (fun k => ⟨_, (unitaryAxis b c k).property, read_unitary F E b c k π⟩)
    (compactSpan.unitary F E b _)

theorem unitary_uniformizer :
    TorusGeneration (Unitary.frame F E b n) (Unitary.level b c) (standardParabolic F E b c).M
      (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom
        (uniformizerUnit F.canonicalTopologicalData)) := by
  apply unitary
  rw [uniformizerUnit_ord]
  exact zero_lt_one

end TorusGeneration
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

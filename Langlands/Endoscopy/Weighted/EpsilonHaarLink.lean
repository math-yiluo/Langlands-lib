import Langlands.Endoscopy.Weighted.RegularDescent
import Langlands.Endoscopy.Weighted.StandardRowComparison
import Langlands.Endoscopy.Weighted.VertexChartScale
import Langlands.Endoscopy.Weighted.StableMeasureProof

/-! # Comparing the inner Levi sums with different Haar conventions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open CentralProjection ValuativeRel RationalLie MeasureTheory
open scoped NNReal

universe t u v w a b i j k

namespace LieEvaluation
variable {F : Type t} [Field F] (L R : LieEvaluation.{t,a,b,i,j,k} F)

/-- Divide the stabilizer measure by the specified factor before taking
the trivial-character sum. -/
def dividedRow (x : L.α) (m : ℝ≥0) (hm : 0 < m) : LieDescentRow F :=
  ⟨L.data x, (L.measures x).divide m hm, fun _ => 1, 1⟩

/-- Compare the original stabilizer measures using one reference compact
volume per class and the two factors attached to the ambient data. -/
structure VolumeChart (x : L.α) (y : R.α) (m n : ℝ≥0) where
  [hausdorff : T2Space (L.data x).G]
  [secondCountable : SecondCountableTopology (L.data x).G]
  [right : (L.data x).dg.IsMulRightInvariant]
  classes : (L.data x).C ≃ (R.data y).C
  volume : (L.data x).C → ℝ≥0
  pos : ∀ c, 0 < volume c
  left_mass : ∀ c, CompactUnit ((m * volume c)⁻¹ • (L.measures x).dt c)
  right_mass : ∀ c, CompactUnit ((n * volume c)⁻¹ • (R.measures y).dt (classes c))
  charts : ∀ c, (L.data x).VertexChart (R.data y) c (classes c)

variable {L R} {x : L.α} {y : R.α} {m n : ℝ≥0}

def VolumeChart.compare (D : L.VolumeChart R x y m n) (hm : 0 < m) (hn : 0 < n) :
    LieDescentRow.Identification (L.dividedRow x m hm) (R.dividedRow y n hn) where
  scalar := rfl
  classes := D.classes
  factor _ _ := rfl
  coord _ c := by
    letI : T2Space (L.dividedRow x m hm).D.G := D.hausdorff
    letI : SecondCountableTopology (L.dividedRow x m hm).D.G := D.secondCountable
    letI : (L.dividedRow x m hm).D.dg.IsMulRightInvariant := D.right
    refine LieSumData.VertexChart.matchedCoordinates
      (A := L.dividedRow x m hm) (B := R.dividedRow y n hn)
      D.classes D.volume D.pos ?_ ?_ c (D.charts c)
    · intro d
      change CompactUnit ((D.volume d)⁻¹ • m⁻¹ • (L.measures x).dt d)
      rw [smul_smul, ← mul_inv_rev]
      exact D.left_mass d
    · intro d
      change CompactUnit ((D.volume d)⁻¹ • n⁻¹ • (R.measures y).dt (D.classes d))
      rw [smul_smul, ← mul_inv_rev]
      exact D.right_mass d

/-- Only related ordinary rows are charted in the two stable towers. -/
structure VolumeTransport (L R : LieEvaluation.{t,a,b,i,j,k} F) (m n : ℝ≥0) where
  relates : L.α → R.α → Prop
  matches_towers : L.tower.Matches R.tower relates (fun _ _ => 1)
  root : relates L.root R.root
  rows : ∀ x y, relates x y → L.VolumeChart R x y m n

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem dividedRow_value (L : LieEvaluation.{t,a,b,i,j,k} F) (x : L.α) (hm : 0 < m) :
    (L.dividedRow x m hm).value = (m : ℂ) * L.raw x := by
  change (1 : ℂ) * (L.data x).value ((L.measures x).divide m hm) (fun _ => 1) = _
  rw [one_mul, LieSumData.value_scale _ (L.measures x) _ (inv_pos.mpr hm) (fun _ => rfl)]
  simp only [NNReal.coe_inv, Complex.ofReal_inv, inv_inv]
  rfl

theorem VolumeTransport.value_eq (D : L.VolumeTransport R m n) (hm : 0 < m) (hn : 0 < n) :
    (m : ℂ) * L.value = (n : ℂ) * R.value := by
  let J := fun x => (m : ℂ) * L.raw x
  let K := fun y => (n : ℂ) * R.raw y
  have h (x y) (hxy : D.relates x y) : J x = 1 * K y := by
    have h := ((D.rows x y hxy).compare hm hn).value_eq
    rw [dividedRow_value, dividedRow_value] at h
    exact h.trans (one_mul _).symm
  have ht := StableTower.transport L.tower R.tower D.relates _ J K
    D.matches_towers h L.root R.root D.root
  rw [one_mul, L.tower.stable_scale (K := L.raw) (r := (m : ℂ)) (J := J) (fun _ => rfl),
    R.tower.stable_scale (K := R.raw) (r := (n : ℂ)) (J := K) (fun _ => rfl)] at ht
  exact ht

end LieEvaluation

namespace CompactLieData
variable {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
  (A B : CompactLieData.{t,u,v,w,a,b,i,j,k} U p)
  (q : A.X.twisted.inducedElliptic) (s : B.X.twisted.inducedElliptic)

/-- Lift the scalar from the ordinary groups into the inner stable sums. -/
def withVolume (m : ℝ≥0) : EpsilonValues A.X.twisted :=
  { A.innerValues with stable := fun l r => (m : ℂ) * (A.stable l r).value }

theorem withVolume_value (m : ℝ≥0) :
    (A.withVolume m).value q = (m : ℂ) * A.innerValues.value q := by
  unfold EpsilonValues.value
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Compare the inner Levi parameters of two occurrences of the same lift.
Only nonzero determinants need ordinary Lie charts. -/
structure HaarLink (m n : ℝ≥0) where
  levis : A.X.Epsilon q.val ≃ B.X.Epsilon s.val
  determinant : ∀ L, A.X.dJ q.val L = B.X.dJ s.val (levis L)
  index : ∀ L, (A.X.twisted.induced q.val).relIndex (A.C.Z q.val L ⊓ A.X.twisted.M') =
    (B.X.twisted.induced s.val).relIndex (B.C.Z s.val (levis L) ⊓ B.X.twisted.M')
  charts : ∀ L, A.X.dJ q.val L ≠ 0 →
    (A.stable q L).VolumeTransport (B.stable s (levis L)) m n

variable {A B q s} {m n : ℝ≥0}

theorem HaarLink.value_eq (D : A.HaarLink B q s m n) (hm : 0 < m) (hn : 0 < n) :
    (A.withVolume m).value q = (B.withVolume n).value s := by
  unfold EpsilonValues.value
  apply Fintype.sum_equiv D.levis
  intro L
  by_cases h : A.X.dJ q.val L = 0
  · have he := (D.determinant L).symm.trans h
    simp [withVolume, innerValues, stableDescentCoeff, h, he]
  · have hv := (D.charts L h).value_eq hm hn
    simp only [withVolume, innerValues, stableDescentCoeff, D.determinant, D.index, hv]

end CompactLieData
end Langlands.Endoscopy.Weighted

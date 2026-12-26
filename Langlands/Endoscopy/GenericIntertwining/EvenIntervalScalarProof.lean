import Langlands.Endoscopy.GenericIntertwining.EvenIntervalScalar
import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrencesProof
import Langlands.Endoscopy.Classical.TitsEvenActionWing
import Langlands.Endoscopy.Classical.TitsEvenGeometry
import Langlands.Endoscopy.Tempered.EvenLeviTopologyProof

/-! # The block scalar at minus one in either even orthogonal chart -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits GLBlocks BC.Intervals
open EvenOrthogonal (Cuts Index StandardFlag)
open EvenOrthogonal.MatrixModel (coord mid mid' rev_mid wingBasis isMiddleBlock_wingBasis)
open EvenOrthogonal.MatrixModel.Comparison (coordEquiv coordEquiv_apply)
open Even.Chart (glPart W)
open Even.Geometry (MatGL diag diag_val bc_diag unitMap)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.SplitBC.PadicPoints Classical

universe u q
attribute [local instance] SplitBC.padic_charZero

namespace EvenBlocks

variable {m n : ℕ} {p : ℕ} [Fact p.Prime] {K : Type q} [Field K]

private lemma neg_exp (z : ℤ) : (-1 : K) ^ (-z) = (-1 : K) ^ z := by
  rw [zpow_neg,← inv_zpow,inv_neg,inv_one]

theorem sign_diag (x y : Lattice n) (h : ∀ i, y i = x i ∨ y i = -x i) :
    torus .even K y (-1) = torus .even K x (-1) := by
  apply congrArg Matrix.diagonal
  funext j
  change (-1 : K) ^ exponent .even y j = (-1 : K) ^ exponent .even x j
  rcases Even.Geometry.halves j with ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [exponent_left,exponent_left]
    rcases h i with he | he <;> simp only [he,neg_exp]
  · rw [exponent_rev_left _ (by decide),exponent_rev_left _ (by decide),neg_exp,neg_exp]
    rcases h i with he | he <;> simp only [he,neg_exp]

private lemma plane_value (x : ClassicalTits.Lattice (m+1)) (i : Coord .even (m+1))
    (hi : i.val = m ∨ i.val = m+1) : (-1 : K) ^ exponent .even x i = (-1 : K) ^ x (Fin.last m) := by
  rcases hi with h | h
  · rw [show i = left .even (Fin.last m) from Fin.ext h,exponent_left]
  · rw [show i = mid' m from Fin.ext h,← rev_mid]
    change (-1 : K) ^ exponent .even x (left .even (Fin.last m)).rev = _
    rw [exponent_rev_left _ (by decide),neg_exp]

private lemma middle_comm [CharZero K] (x : ClassicalTits.Lattice (m+1)) (ρ : K) (hρ : ρ ≠ 0) :
    Commute (diag K x (-1)) (wingBasis m ρ hρ) := by
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,diag_val,torus]
  ext i j
  erw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  change (-1 : K) ^ exponent .even x i * _ = _ * (-1 : K) ^ exponent .even x j
  by_cases h : (wingBasis m ρ hρ).val i j = 0
  · rw [h,zero_mul,mul_zero]
  rcases isMiddleBlock_wingBasis ρ hρ i j h with he | ⟨hi,hj⟩
  · rw [show i = j from Fin.ext he,mul_comm]
  · rw [plane_value x i hi,plane_value x j hj,mul_comm]

private lemma interval (F : PadicField.{u} p) (c : Cuts n) (k : c.ends) :
    glPart c (Pi.mulSingle k (GeneralLinear.scalar (-1)) : c.Blocks F.Carrier) =
      diag F.Carrier (∑ j, axis (slot c k j)) (-1) := by
  have h := GLBlocks.read_scalar F .sp (first_mem c k)
  rw [GLBlocks.block_eq_sum .sp (first_mem c k)] at h
  apply Units.ext
  rw [diag_val]
  have he : Units.map (algebraMap F.Carrier F.Carrier).toMonoidHom (-1) = -1 := by
    ext; simp
  rw [he] at h
  exact h

private lemma block_raw (F : PadicField.{u} p) (d : F.Carrierˣ) (c : Cuts m)
    (x : c.Blocks F.Carrier) (g : MatGL (m+1) F.Carrier)
    (hg : ∀ i j : Index m, g.val (coord m i) (coord m j) =
      c.blockAction x (1 : EvenOrthogonal.full (m - c.last) d) (Pi.single j 1) i) :
    g = glPart c.widen x := by
  let s : StandardFlag m d := ⟨c,none⟩
  obtain ⟨e,he⟩ := (Tempered.evenLeviTopologyStatement F m d).1 s (.inl rfl)
  apply Units.ext
  ext i j
  let a := (Tempered.EvenSignedLift.order c).trans (coordEquiv m)
  obtain ⟨i,rfl⟩ := a.surjective i
  obtain ⟨j,rfl⟩ := a.surjective j
  unfold a
  rw [Equiv.trans_apply,Equiv.trans_apply,coordEquiv_apply,coordEquiv_apply,hg,
    Even.Chart.gl_entry]
  have h := Even.Chart.block_entry F he x 1 i j
  rw [he] at h
  rw [show (1 : EvenOrthogonal.special (m - s.cuts.last) d).val = 1 from rfl,
    Even.Chart.matrix_one] at h
  exact h

private lemma wing_raw (F : PadicField.{u} p) (d : F.Carrierˣ) (c : Cuts m)
    (w : {w : F.Carrier // w ^ 2 = d.val}) (x : c.finish.Blocks F.Carrier)
    (g : MatGL (m+1) F.Carrier)
    (hg : ∀ i j : Index m, g.val (coord m i) (coord m j) = c.wingAction w x (Pi.single j 1) i) :
    g * W w m = W w m * glPart c.finish x := by
  obtain ⟨e,he⟩ := (Tempered.evenLeviTopologyStatement F m d).2 c w
  have heq : g = (e x).val.val := by
    apply Units.ext
    ext i j
    obtain ⟨i,rfl⟩ := (coordEquiv m).surjective i
    obtain ⟨j,rfl⟩ := (coordEquiv m).surjective j
    rw [coordEquiv_apply,coordEquiv_apply,hg,he]
  rw [heq]
  exact Even.Chart.wing_chart F he x

end EvenBlocks

open EvenBlocks in
theorem evenIntervalScalar : EvenIntervalScalarStatement.{u,q} := by
  intro p hp F m d
  refine ⟨?_,?_,?_⟩
  · intro c k g hg
    rw [block_raw F d c _ g hg]
    erw [interval F c.widen k,diag_val]
  · intro c w k g hg
    have h := wing_raw F d c w _ g hg
    rw [interval F c.finish k] at h
    have he : g = diag F.Carrier (∑ j, axis (slot c.finish k j)) (-1) := by
      exact mul_right_cancel (h.trans (middle_comm _ _ _).symm)
    rw [he,diag_val]
  · intro K hK h0 hA ρ hρ g x y hg hxy
    have he : g = diag F.Carrier x (-1) := Units.ext (hg.trans (diag_val _ _ _).symm)
    have hu : unitMap K (-1 : F.Carrierˣ) = -1 := by ext; simp [unitMap]
    change (Even.Geometry.readGL hρ g).val = torus .even K y (unitMap K (-1 : F.Carrierˣ))
    rw [Even.Geometry.readGL,he,bc_diag,hu,sign_diag x y hxy,← diag_val]
    have hc := middle_comm x ρ (Even.root_ne_zero hρ)
    rw [mul_assoc,show diag K x (-1) * Even.splitting m d ρ hρ =
      Even.splitting m d ρ hρ * diag K x (-1) from hc,inv_mul_cancel_left]

end Langlands.Endoscopy.GenericIntertwining

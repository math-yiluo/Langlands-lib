import Langlands.GroupScheme.Examples.HermitianMatrixGroupScheme
import Langlands.Shimura.Unitary.Similitude

/-! # Special unitary kernels in Hermitian matrix coordinates -/

noncomputable section

namespace Langlands.GroupScheme.HermitianMatrix

open SU3Root Langlands.Shimura

variable {K A L n : Type*} [CommRing K] [Ring A] [Algebra K A]
  [CommRing L] [Fintype n] [DecidableEq n] {c : RingInvolution L}
  (σ : AlgebraInvolution K A) (H : Form c n) (chart : A ≃+* Matrix n n L)
  (hchart : ∀ x : A, chart (σ x) =
    (↑H.gram⁻¹ : Matrix n n L) * adjoint c (chart x) * H.gram)

include hchart in
/-- The multiplier-one equation becomes preservation of the Gram matrix. -/
theorem preserves_chart_iff (x : Aˣ) :
    Preserves H (chart x) ↔ (x : A) * σ x = 1 := by
  have hgram : (H.gram : Matrix n n L) * chart (σ x) =
      adjoint c (chart x) * H.gram := by
    rw [hchart, ← Matrix.mul_assoc, ← Matrix.mul_assoc, gram_mul_gram_inv, Matrix.one_mul]
  calc
    Preserves H (chart x) ↔
        (H.gram : Matrix n n L) * (chart (σ x) * chart x) = H.gram * 1 := by
      rw [← Matrix.mul_assoc, hgram, Matrix.mul_one]
      rfl
    _ ↔ chart (σ x) * chart x = 1 := Units.mul_right_inj H.gram
    _ ↔ σ x * (x : A) = 1 := by
      rw [← map_mul, ← map_one chart]
      exact chart.injective.eq_iff
    _ ↔ (x : A) * σ x = 1 := by
      change (σ.units x : A) * (x : A) = 1 ↔ (x : A) * (σ.units x : A) = 1
      rw [← Units.val_mul, ← Units.val_mul, Units.val_eq_one, Units.val_eq_one]
      exact mul_eq_one_comm

variable {U : Subgroup σ.similitudes}
  (hU : ∀ g : σ.similitudes, g ∈ U ↔
    σ.multiplier g = 1 ∧ (chart (σ.underlyingUnit g : A)).det = 1)

/-- In a Hermitian adjoint chart, the subgroup cut out by multiplier one and
determinant one identifies with the special unitary matrix group. -/
def specialUnitaryChartEquiv : U ≃* specialUnitarySubgroup H := by
  let e := Units.mapEquiv chart.toMulEquiv
  let f := e.toMonoidHom.comp (σ.underlyingUnit.comp U.subtype)
  let ψ : U →* specialUnitarySubgroup H := f.codRestrict _ (fun x => by
    obtain ⟨hm, hd⟩ := (hU x.1).mp x.2
    have hs := (σ.mem_similitudes_iff x.1.1).mp x.1.2
    change (σ.underlyingUnit x.1 : A) * σ (σ.underlyingUnit x.1) =
      algebraMap K A (σ.multiplier x.1 : K) at hs
    rw [hm, Units.val_one, map_one] at hs
    refine (mem_specialUnitarySubgroup H _).mpr
      ⟨(preserves_chart_iff σ H chart hchart _).mpr hs, ?_⟩
    exact Units.val_eq_one.mp hd)
  refine MulEquiv.ofBijective ψ ⟨?_, ?_⟩
  · intro x y heq
    have hunit : σ.underlyingUnit x.1 = σ.underlyingUnit y.1 :=
      e.injective (congrArg Subtype.val heq)
    have hm : σ.multiplier x.1 = σ.multiplier y.1 :=
      ((hU x.1).mp x.2).1.trans ((hU y.1).mp y.2).1.symm
    exact Subtype.ext (Subtype.ext (Prod.ext hunit hm))
  · intro y
    let a : Aˣ := e.symm y.1
    have hy : e a = y.1 := e.apply_symm_apply _
    have hval : chart (a : A) = y.1.val := congrArg Units.val hy
    obtain ⟨hp, hd⟩ := (mem_specialUnitarySubgroup H y.1).mp y.2
    have ha : (a : A) * σ a = 1 :=
      (preserves_chart_iff σ H chart hchart a).mp (hval.symm ▸ hp)
    let g : σ.similitudes := ⟨(a, 1), (σ.mem_similitudes_iff _).mpr (by simpa using ha)⟩
    have hg : g ∈ U := (hU g).mpr ⟨rfl, by
      change (chart (a : A)).det = 1
      rw [hval]
      exact Units.val_eq_one.mpr hd⟩
    exact ⟨⟨g, hg⟩, Subtype.ext hy⟩

@[simp] theorem specialUnitaryChartEquiv_apply_val (x : U) :
    (specialUnitaryChartEquiv σ H chart hchart hU x).1.val =
      chart (σ.underlyingUnit x.1 : A) := rfl

end Langlands.GroupScheme.HermitianMatrix

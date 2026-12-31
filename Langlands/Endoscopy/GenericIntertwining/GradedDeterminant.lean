import Langlands.Endoscopy.GenericIntertwining.LeviCoordinates

/-! # Determinants on the grades of a central cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits

variable {G : Type*} [Group G] {kind : Kind} {n : ℕ} {k : Type*} [Field k]
    {U : Frame kind n k G} {T : Subgroup G} {x : Lattice n}
    {ν : kˣ →* Multiplicative ℤ} {ϖ : kˣ}

namespace CentralIn

private theorem supported (hc : CentralIn U T x) (hv : (ν ϖ).toAdd ≠ 0) (g : T)
    (i j : Coord kind n) (h : U.read g.val i j ≠ 0) : exponent kind x i = exponent kind x j := by
  have e := congrFun (congrFun (hc g.val g.property ϖ) i) j
  rw [torus, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm _ (U.read g.val i j)] at e
  have he : ϖ ^ exponent kind x i = ϖ ^ exponent kind x j := by
    apply Units.ext
    simp only [Units.val_zpow_eq_zpow_val]
    exact (mul_left_cancel₀ h e).symm
  have hh := congrArg (fun u => (ν u).toAdd) he
  simp only [map_zpow, toAdd_zpow, smul_eq_mul] at hh
  exact mul_right_cancel₀ hv hh

/-- Keep the indicated rows of the matrix and replace the other rows by
those of the identity. The determinant is that of the indicated diagonal block. -/
def gradeRows (U : Frame kind n k G) (x : Lattice n) (a : ℤ) (g : G) : Square kind n k :=
  fun i j => if exponent kind x i = a then U.read g i j else (1 : Square kind n k) i j

variable (hc : CentralIn U T x) (hu : U.Faithful) (hv : (ν ϖ).toAdd ≠ 0)
include hc hu hv in
private theorem gradeRows_mul (a : ℤ) (g h : T) :
    gradeRows U x a (g * h).val = gradeRows U x a g.val * gradeRows U x a h.val := by
  ext i j
  by_cases hi : exponent kind x i = a
  · simp only [gradeRows, hi, ite_true, Subgroup.coe_mul, hu.2.2, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases he : U.read g.val i l = 0
    · rw [he, zero_mul, zero_mul]
    rw [ite_eq_left ((hc.supported hv g i l he).symm.trans hi)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [gradeRows, hi]
    · exact fun l _ hl => by simp [gradeRows, hi, Ne.symm hl]
    · simp

/-- The determinant on a single grade, as a character on the larger Levi. -/
def gradeDet (hc : CentralIn U T x) (hu : U.Faithful) (hv : (ν ϖ).toAdd ≠ 0) (a : ℤ) :
    T →* kˣ :=
  MonoidHom.toHomUnits (show T →* k from
    { toFun := fun g => (gradeRows U x a g.val).det
      map_one' := by
        have he : gradeRows U x a 1 = 1 := by ext; simp [gradeRows, hu.2.1]
        rw [Subgroup.coe_one, he, Matrix.det_one]
      map_mul' := fun g h => by rw [gradeRows_mul hc hu hv, Matrix.det_mul] })

/-- The product of determinants weighted by their integral grades. -/
def gradedDet (hc : CentralIn U T x) (hu : U.Faithful) (hv : (ν ϖ).toAdd ≠ 0) : T →* kˣ :=
  ∏ a ∈ Finset.univ.image (exponent kind x), (hc.gradeDet hu hv a) ^ a

include hc hu hv in
theorem continuous_gradedDet [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace k] [IsTopologicalRing k] (hr : Continuous U.read) :
    Continuous (hc.gradedDet hu hv) := by
  have he (a : ℤ) : Continuous (fun g : T => (hc.gradeDet hu hv a g : k)) := by
    change Continuous (fun g : T => (gradeRows U x a g.val).det)
    apply Continuous.matrix_det
    refine continuous_matrix fun i j => ?_
    by_cases h : exponent kind x i = a
    · simp only [gradeRows, h, ite_true]
      exact (hr.comp continuous_subtype_val).matrix_elem i j
    · simp only [gradeRows, h, ite_false]
      exact continuous_const
  have hu' (a : ℤ) : Continuous (hc.gradeDet hu hv a) :=
    Units.continuous_iff.mpr ⟨he a, (he a).comp continuous_inv⟩
  change Continuous (fun g : T => hc.gradedDet hu hv g)
  simp only [gradedDet, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
  exact continuous_finsetProd _ fun a _ => (hu' a).zpow a

private theorem powers {ι : Type*} (s : kˣ) (S : Finset ι) (f : ι → ℤ) :
    s ^ (∑ i ∈ S, f i) = ∏ i ∈ S, s ^ f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, zpow_add, ih, Finset.prod_insert hi]

include hc hu hv in
theorem gradeDet_torus (a : ℤ) (g : T) {y : Lattice n} {s : kˣ} (hg : U.read g.val = torus kind k y s) :
    hc.gradeDet hu hv a g = s ^ ∑ i : Coord kind n with exponent kind x i = a, exponent kind y i := by
  have he : gradeRows U x a g.val = Matrix.diagonal (fun i => if exponent kind x i = a then
      (s : k) ^ exponent kind y i else 1) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [gradeRows, hg, torus]
    · simp [gradeRows, hg, torus, h]
  apply Units.ext
  change (gradeRows U x a g.val).det = _
  rw [he, Matrix.det_diagonal, ← Finset.prod_filter, powers, Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val]

private theorem trace_pairing (kind : Kind) (x y : Lattice n) :
    (∑ i : Coord kind n, exponent kind x i * exponent kind y i) =
      (if kind = .linear then 1 else 2) * dotProduct x y := by
  by_cases hk : kind = .linear
  · subst kind
    simp only [ite_true, one_mul]
    change (∑ i : Fin n, exponent .linear x i * exponent .linear y i) = _
    exact Finset.sum_congr rfl fun i _ => by simp [exponent, i.isLt]
  let f (i : Coord kind n) : ℤ := if h : i.val < n then x ⟨i.val, h⟩ * y ⟨i.val, h⟩ else 0
  have hs : dotProduct x y = ∑ i, f i := by
    refine Fintype.sum_of_injective (left kind) ?_ (fun i => x i * y i) f ?_ ?_
    · exact fun _ _ he => Fin.ext (congrArg (fun i : Coord kind n => i.val) he)
    · intro i hi
      have hn : ¬ i.val < n := fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩
      exact dite_eq_right hn
    · exact fun i => by simp [f, left]
  have hrev : (∑ i : Coord kind n, f i.rev) = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  rw [ite_eq_right hk, two_mul, hs]
  conv_rhs =>
    rhs
    rw [← hrev]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < n
  · have hdim : 2 * n ≤ kind.dim n := by cases kind <;> simp_all [Kind.dim]
    have hn : ¬ i.rev.val < n := by rw [Fin.val_rev]; omega
    simp only [exponent, f, dite_eq_left hi, dite_eq_right hn, add_zero]
  · simp only [exponent, hi, dite_false, f, zero_add]
    split <;> simp

include hc hu hv in
theorem gradedDet_torus (g : T) {y : Lattice n} {s : kˣ} (hg : U.read g.val = torus kind k y s) :
    hc.gradedDet hu hv g = s ^ ((if kind = .linear then (1 : ℤ) else 2) * dotProduct x y) := by
  let e := exponent kind x
  rw [← trace_pairing, ← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ.image e) (g := e)
    (fun i hi => Finset.mem_image_of_mem e hi), powers]
  simp only [gradedDet, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [gradeDet_torus hc hu hv a g hg, ← zpow_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_comm, ← (Finset.mem_filter.mp hi).2]

end CentralIn
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

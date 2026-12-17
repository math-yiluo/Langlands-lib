import Langlands.Endoscopy.Real.RealEllipticCornerStatement
import Langlands.Endoscopy.Real.RealEllipticComplexificationStatement

/-! # Oriented signed frames in the split coordinates of the vector representation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticCohomology EllipticFiltration EllipticCorner
  EllipticToral EllipticPosition EllipticExponential

namespace EllipticFrame

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s}

def pairs (m : ℕ) : Space m ℂ →ₗ[ℂ] Pairs m where
  toFun v i := (v (.inl i),v (.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Columns of the isotropic frame expressed in the pinned split coordinates. -/
def frame (r : ℂ) (E : ComplexChart e) : Mat m :=
  LinearMap.toMatrix' ((Matrix.toLin' (changeBasis m r)).comp
    (E.coord.symm.toLinearMap.comp (pairs m)))

end EllipticFrame

open EllipticFrame

/-- Orient a chart by changing at most its zero-frequency plane. -/
def RealEllipticFrameStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s) (E : ComplexChart e)
    (r : ℂ), r ^ 2 = d.val → ∃ (f : Chart d s) (F : ComplexChart f),
      (∀ v (i : Fin m), F.coord v (some i) = E.coord v (some i)) ∧ (frame r F).det = 1


namespace EllipticFrame

variable {m : ℕ} {d : ℝˣ} {s : PairSigns m} {e : Chart d s} {r : ℂ}

open _root_.Matrix

theorem apply (r : ℂ) (E : ComplexChart e) (v : Space m ℂ) :
    frame r E *ᵥ v = changeBasis m r *ᵥ E.coord.symm (pairs m v) := by
  rw [frame, LinearMap.toMatrix'_mulVec]; rfl

theorem column (r : ℂ) (E : ComplexChart e) (i j : Index m) :
    frame r E j i = (changeBasis m r *ᵥ E.coord.symm (pairs m (Pi.single i 1))) j := by
  rw [← apply, Matrix.mulVec_single_one]; rfl

theorem change (r : ℂ) (v : Space m ℂ) :
    (changeBasis m r *ᵥ v) (.inl none) = v (.inl none) + r * v (.inr none) ∧
    (changeBasis m r *ᵥ v) (.inr none) = v (.inl none) - r * v (.inr none) ∧
    ∀ i : Fin m, (changeBasis m r *ᵥ v) (.inl (some i)) = v (.inl (some i)) ∧
      (changeBasis m r *ᵥ v) (.inr (some i)) = v (.inr (some i)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option, changeBasis,
    ite_mul, sub_eq_add_neg]

theorem change_pair (hr : r ^ 2 = d.val) (v w : Space m ℂ) :
    ∑ i : Index m, (changeBasis m r *ᵥ v) i * (changeBasis m r *ᵥ w) i.swap =
    pairing m (complexUnit d) v w := by
  have hv := change r v
  have hw := change r w
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Sum.swap_inl, Sum.swap_inr,
    hv.1, hv.2.1, hw.1, hw.2.1, (hv.2.2 _).1, (hv.2.2 _).2, (hw.2.2 _).1, (hw.2.2 _).2,
    pairing, Finset.sum_add_distrib, show (complexUnit d).val = r^2 from hr.symm]
  ring

theorem isometry (hr : r ^ 2 = d.val) (E : ComplexChart e) :
    EllipticFiltration.Isometry (frame r E) := by
  intro i j
  simp only [column, change_pair hr, ← E.isometry, E.coord.apply_symm_apply]
  cases i <;> cases j <;> simp [cross, pairs, Pi.single_apply, eq_comm]

theorem rotation (r : ℂ) (E : ComplexChart e) (a : Points m) (v : Space m ℂ) :
    frame r E *ᵥ (diagonal (torus a) *ᵥ v) =
      changeBasis m r *ᵥ (E.rotate a).val (E.coord.symm (pairs m v)) := by
  rw [apply]
  congr 1
  apply E.coord.injective
  rw [E.coord.apply_symm_apply, E.rotate_apply, E.coord.apply_symm_apply]
  funext i
  simp [pairs,scale,pairScale, Matrix.mulVec_diagonal, torus]

theorem conjugate (hr : star r = if Even m then -r else r) (v : Space m ℂ) (j : Index m) :
    (changeBasis m r *ᵥ star v) j = star ((changeBasis m r *ᵥ v) (realIndex m j)) := by
  have hv := change r v
  have hw := change r (star v)
  by_cases hm : Even m <;> rcases j with (_|i)|(_|i) <;>
    simp [realIndex, hm, Equiv.swap_apply_def, hv.1, hv.2.1, hw.1, hw.2.1,
      (hv.2.2 _).1, (hv.2.2 _).2, (hw.2.2 _).1, (hw.2.2 _).2, hr, sub_eq_add_neg]

theorem inverse_pair (E : ComplexChart e) (i : Half m) :
    E.coord.symm (pairs m (Pi.single (.inr i) 1)) =
      ((s i : ℤ) : ℂ) • star (E.coord.symm (pairs m (Pi.single (.inl i) 1))) := by
  apply E.coord.injective
  rw [E.coord.apply_symm_apply, map_smul, E.conjugation, E.coord.apply_symm_apply]
  funext j
  by_cases h : j = i
  · subst j
    rcases Int.units_eq_one_or (s i) with hs|hs <;>
      simp [pairs, descent, ellipticSigns, Pi.single_apply, hs]
  · simp [pairs, descent, Pi.single_apply, h]

theorem columns (hr : star r = if Even m then -r else r) (E : ComplexChart e) :
    Columns s (frame r E) := by
  intro j i
  rw [column, column, inverse_pair, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, conjugate hr]

theorem squareRoot (hs : RealEllipticSignatureStatement) (e : Chart d s) :
    ∃ r : ℂ, r^2 = d.val ∧ star r = if Even m then -r else r := by
  have hd := (hs m d).2.mp ⟨s,⟨e⟩⟩
  rw [pow_succ] at hd
  by_cases hm : Even m
  · rw [hm.neg_one_pow, one_mul, neg_one_mul] at hd
    refine ⟨Complex.I * Real.sqrt (-d.val), ?_, by simp [hm]⟩
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd.le]
    simp
  · rw [(Nat.not_even_iff_odd.mp hm).neg_one_pow, neg_mul_neg, one_mul, one_mul] at hd
    refine ⟨Real.sqrt d.val, ?_, by simp [hm]⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd.le]

variable {f : Chart d s} {E : ComplexChart e} {F : ComplexChart f}

theorem cross_left (i : Half m) (x : Pairs m) :
    cross (pairs m (Pi.single (.inl i) 1)) x = (x i).2 := by
  simp [cross, pairs, Pi.single_apply, ite_mul]

theorem cross_right (i : Half m) (x : Pairs m) :
    cross (pairs m (Pi.single (.inr i) 1)) x = (x i).1 := by
  simp [cross, pairs, Pi.single_apply, ite_mul]

theorem separate (E : ComplexChart e) {v w : Space m ℂ}
    (he : ∀ y, pairing m (complexUnit d) v y = pairing m (complexUnit d) w y) : v = w := by
  apply E.coord.injective
  funext i
  have hv (x : Pairs m) : cross x (E.coord v) = cross x (E.coord w) := by
    have h := he (E.coord.symm x)
    rw [← E.isometry, ← E.isometry, E.coord.apply_symm_apply] at h
    simpa only [cross, mul_comm, add_comm] using h
  exact Prod.ext (by simpa only [cross_right] using hv (pairs m (Pi.single (.inr i) 1)))
    (by simpa only [cross_left] using hv (pairs m (Pi.single (.inl i) 1)))

theorem same (r : ℂ) (he : ∀ v (i : Fin m), F.coord v (some i) = E.coord v (some i))
    (i : Fin m) (j : Index m) :
    frame r F j (.inl (some i)) = frame r E j (.inl (some i)) ∧
    frame r F j (.inr (some i)) = frame r E j (.inr (some i)) := by
  have h (x : Pairs m) (hx : ∀ v, cross x (F.coord v) = cross x (E.coord v)) :
      F.coord.symm x = E.coord.symm x := by
    apply separate E
    intro y
    rw [← F.isometry, ← E.isometry, F.coord.apply_symm_apply, E.coord.apply_symm_apply, hx]
  constructor <;> rw [column, column, h] <;> intro v <;> simp only [cross_left, cross_right, he]

open EllipticKilling EllipticSingular EllipticVector EllipticSpin EllipticWord EllipticSplitting
  EllipticCone EllipticDescent EllipticTriple

/-- Evaluate a weight ending in zero against the diagonal entries in the paired frame. -/
def differential (r : ℂ) (E : ComplexChart e) (w : Fin m → ℝ) : Module.Dual ℂ (algebra m) where
  toFun T := ∑ i : Fin m, (w i : ℂ) * ∑ j : Index m, frame r E j (.inr (some i)) *
    (matrix T * frame r E) j.swap (.inl (some i))
  map_add' T T' := by
    rw [show matrix (T + T') = matrix T + matrix T' from map_add LinearMap.toMatrix' T.val T'.val]
    simp only [add_mul, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c T := by
    rw [show matrix (c • T) = c • matrix T from map_smul LinearMap.toMatrix' c T.val]
    simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem differential_same (r : ℂ) (he : ∀ v (i : Fin m), F.coord v (some i) = E.coord v (some i))
    (w : Fin m → ℝ) : differential r F w = differential r E w := by
  ext T
  simp only [differential, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    (same r he _ _).1, (same r he _ _).2]

theorem diagonal_entry {Q : Mat m} (ho : EllipticFiltration.Isometry Q) (B : Mat m) (i : Half m) :
    ∑ j : Index m, Q j (.inr i) * (Q * B) j.swap (.inl i) = B (.inl i) (.inl i) := by
  simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, ho _ _, ite_mul]

variable [NeZero m] {G : Type*} [Group G] [MulAction G (algebra m)] {ρ : G →* Mat m}
  {ι : Point (X m) →* G} {U V : Subgroup G} {S A : MulAut G} {τ B : algebra m → algebra m}
  {w : Fin m → ℝ}

theorem pairing_weight (k : RealEllipticKillingStatement) (w : Fin m → ℝ) (T : algebra m) :
    killingForm ℂ (algebra m) (cartan fun i => (extend (scaled w) i : ℂ)) T =
      ∑ i : Fin m, (w i : ℂ) * matrix T (.inl (some i)) (.inl (some i)) := by
  let x := fun i : Half m => matrix T (.inl i) (.inl i)
  have he : killingForm ℂ (algebra m) (cartan fun i => (extend (scaled w) i : ℂ)) T =
      killingForm ℂ (algebra m) (cartan fun i => (extend (scaled w) i : ℂ)) (cartan x) := by
    rw [k,k]
    congr 1
    simp only [cartan, matrix_ofMatrix, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | inl i => simp [EllipticKilling.signs, x]
    | inr i => simp [EllipticKilling.signs, x, skew_entry T (.inr i) (.inr i)]
  rw [he, (cartan_dual k w).dual, Fintype.sum_option]
  simp [extend,x]

theorem represents (k : RealEllipticKillingStatement) (R : Realization ρ U V matrix)
    (hr : r^2 = d.val) {h : G} (hh : ρ h = frame r E) (w : Fin m → ℝ) :
    Represents (differential r E w) h (cartan fun i => (extend (scaled w) i : ℂ)) := by
  intro T
  have hx := R.mul h T
  rw [hh] at hx
  rw [pairing_weight k]
  simp only [differential, LinearMap.coe_mk, AddHom.coe_mk, ← hx, diagonal_entry (isometry hr E)]

/-- A limit to the Whittaker orbit forces the ordered signs of the original real chart. -/
theorem alternating_of_cone (orient : RealEllipticFrameStatement)
    (corner : RealEllipticCornerStatement) (k : RealEllipticKillingStatement)
    (tr : RealEllipticTripleStatement) (c : RealEllipticConeStatement)
    (ex : RealEllipticExponentialStatement) (R : Realization ρ U V matrix)
    (t : VectorTorus ρ ι) (a : Actions ρ matrix U V S A τ B) (hs : Covers ρ)
    (ha : StrictAnti w) (hp : ∀ i, 0 < w i) (hr : r^2 = d.val)
    (hreal : star r = if Even m then -r else r) (hl : InCone S (differential r E w)) :
    s = alternating m := by
  obtain ⟨f,F,he,hdet⟩ := orient m d s e E r hr
  obtain ⟨h,hh⟩ := hs _ (isometry hr F) hdet
  rw [← differential_same r he] at hl
  exact of_cone corner k tr c ex R t a hs ha hp (cartan_dual k w) (represents k R hr hh w)
    hl (hh.symm ▸ columns hreal F)

end EllipticFrame

end Langlands.Endoscopy.Real

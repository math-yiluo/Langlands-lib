import Langlands.Endoscopy.Real.RealEllipticConnectedStatement

/-! # The two symplectic determinants in sign block coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticCohomology EllipticDiscriminant

namespace EllipticConnected

variable {m : ℕ} {r : PairSigns m}

private def row : Orbits m → Axes m
  | .inl (.inl p) => .inl p.val.2
  | .inl (.inr p) => .inr p.val.1
  | .inr i => .inr i

private def col : Orbits m → Axes m
  | .inl (.inl p) => .inl p.val.1
  | .inl (.inr p) => .inl p.val.2
  | .inr i => .inl i

/-- Read the strict lower triangle of A and the upper triangle of C, including
its diagonal, on pairs of equal sign. -/
private def coords (r : PairSigns m) : lie r →ₗ[ℂ] (Roots r → ℂ) where
  toFun X k := X.val (row k.val) (col k.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def aEntry (x : Roots r → ℂ) (i j : Fin m) : ℂ :=
  if h : j < i then
    if e : r (some j) = r (some i) then x ⟨.inl (.inl ⟨(j, i), h⟩), e⟩ else 0
  else 0

private def cEntry (x : Roots r → ℂ) (i j : Fin m) : ℂ :=
  if h : i < j then
    if e : r (some j) = r (some i) then x ⟨.inl (.inr ⟨(i, j), h⟩), e⟩ else 0
  else if h : j < i then
    if e : r (some i) = r (some j) then x ⟨.inl (.inr ⟨(j, i), h⟩), e⟩ else 0
  else x ⟨.inr i, rfl⟩

private lemma cEntry_symm (x : Roots r → ℂ) (i j : Fin m) : cEntry x i j = cEntry x j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [cEntry, h, h.not_gt]
  · rfl
  · simp [cEntry, h, h.not_gt]

/-- Fill the chamber matrix, including the forced partners of all chosen entries. -/
private def fill (x : Roots r → ℂ) : chamber r := by
  let A := Matrix.of (aEntry x)
  let C := Matrix.of (cEntry x)
  let X : Mat m := Matrix.fromBlocks A 0 C (-A.transpose)
  have hx : X ∈ lie r := by
    constructor
    · rintro (i|i) (j|j) h <;> change r (some i) ≠ r (some j) at h
      · simp [X, A, aEntry, Ne.symm h]
      · simp [X]
      · rcases lt_trichotomy i j with g | rfl | g
        · simp [X, C, cEntry, g, Ne.symm h]
        · exact (h rfl).elim
        · simp [X, C, cEntry, g, g.not_gt, h]
      · simp [X, A, aEntry, h]
    · rintro (i|i) (j|j) <;> simp [X, C, orientation, cEntry_symm x i j]
  refine ⟨⟨X, hx⟩, ?_, ?_⟩
  · intro i j h
    change X (.inl i) (.inl j) = 0
    simp [X, A, aEntry, h.not_gt]
  · intro i j
    rfl

private lemma coords_fill (x : Roots r → ℂ) : coords r (fill x).val = x := by
  funext k
  rcases k with ⟨(⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | i, e⟩
  · change i < j at h
    change r (some i) = r (some j) at e
    change aEntry x j i = _
    rw [aEntry, dite_eq_left h, dite_eq_left e]
  · change i < j at h
    change r (some j) = r (some i) at e
    change cEntry x i j = _
    rw [cEntry, dite_eq_left h, dite_eq_left e]
  · change cEntry x i i = _
    rw [cEntry, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]

/-- Transposition preserves both the sign condition and the symplectic relation. -/
private def trans (r : PairSigns m) : Module.End ℂ (lie r) where
  toFun X := ⟨X.val.transpose, by
    constructor
    · intro i j h
      exact X.property.1 j i (Ne.symm h)
    · intro i j
      rw [Matrix.transpose_apply, Matrix.transpose_apply, mul_comm (orientation i)]
      exact X.property.2 j i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma trans_trans (X : lie r) : trans r (trans r X) = X := rfl

private lemma coords_trans_chamber (X : chamber r) : coords r (trans r X.val) = 0 := by
  funext k
  rcases k with ⟨(⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | i, e⟩
  · exact X.property.1 i j (le_of_lt h)
  · exact X.property.2 j i
  · exact X.property.2 i i

private lemma a_zero {X : lie r} (h : coords r X = 0) {i j : Fin m} (g : i < j) :
    X.val (.inl j) (.inl i) = 0 := by
  by_cases e : r (some i) = r (some j)
  · exact congrFun h ⟨.inl (.inl ⟨(i, j), g⟩), e⟩
  · exact X.property.1 _ _ (Ne.symm e)

private lemma c_zero {X : lie r} (h : coords r X = 0) (i j : Fin m) :
    X.val (.inr i) (.inl j) = 0 := by
  by_cases e : r (some i) = r (some j)
  · rcases lt_trichotomy i j with g | rfl | g
    · exact congrFun h ⟨.inl (.inr ⟨(i, j), g⟩), e.symm⟩
    · exact congrFun h ⟨.inr i, rfl⟩
    · have hz : X.val (.inr j) (.inl i) = 0 := congrFun h ⟨.inl (.inr ⟨(j, i), g⟩), e⟩
      rw [X.property.2]
      simp [hz]
  · exact X.property.1 _ _ e

private def both (r : PairSigns m) : lie r →ₗ[ℂ] (Roots r → ℂ) × (Roots r → ℂ) :=
  (coords r).prod ((coords r).comp (trans r))

private lemma both_apply (X : lie r) : both r X = (coords r X, coords r (trans r X)) := rfl

private lemma both_surjective (r : PairSigns m) : Function.Surjective (both r) := by
  rintro ⟨x, y⟩
  refine ⟨(fill x).val + trans r (fill y).val, ?_⟩
  rw [both_apply, map_add, map_add, trans_trans, map_add, coords_fill, coords_fill,
    coords_trans_chamber, coords_trans_chamber, add_zero, zero_add]

private lemma coords_torus {X : lie r} (h : X ∈ torus r) : coords r X = 0 := by
  funext k
  apply h (row k.val) (col k.val)
  rcases k with ⟨(⟨⟨i, j⟩, g⟩ | ⟨⟨i, j⟩, g⟩) | i, e⟩
  · exact fun he => (ne_of_lt g) (Sum.inl.inj he.symm)
  · exact Sum.inr_ne_inl
  · exact Sum.inr_ne_inl

/-- The two projections together read every independent off-diagonal entry. -/
private lemma ker_both (r : PairSigns m) : LinearMap.ker (both r) = torus r := by
  ext X
  rw [LinearMap.mem_ker]
  change (coords r X, coords r (trans r X)) = (0, 0) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h, ht⟩
    have ha (i j : Fin m) (g : i ≠ j) : X.val (.inl i) (.inl j) = 0 := by
      rcases lt_or_gt_of_ne g with l | l
      · exact a_zero ht l
      · exact a_zero h l
    rintro (i|i) (j|j) g
    · exact ha i j (fun e => g (congrArg Sum.inl e))
    · exact c_zero ht j i
    · exact c_zero h i j
    · rw [X.property.2]
      change _ * X.val (.inl j) (.inl i) = 0
      rw [ha j i (fun e => g (congrArg Sum.inr e.symm)), mul_zero]
  · intro h
    exact ⟨coords_torus h, coords_torus (X := trans r X) (fun i j g => h j i (Ne.symm g))⟩

private lemma chamber_injective (r : PairSigns m) :
    Function.Injective ((coords r).domRestrict (chamber r)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hX
  have ht : X.val ∈ torus r := by
    rw [← ker_both, LinearMap.mem_ker]
    exact Prod.ext hX (coords_trans_chamber X)
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change X.val.val i j = 0
  by_cases h : i = j
  · subst j
    cases i with
    | inl i => exact X.property.1 i i le_rfl
    | inr i =>
      rw [X.val.property.2]
      change _ * X.val.val (.inl i) (.inl i) = 0
      rw [X.property.1 i i le_rfl, mul_zero]
  · exact ht i j h

private def chamberChart (r : PairSigns m) : chamber r ≃ₗ[ℂ] (Roots r → ℂ) :=
  LinearEquiv.ofBijective ((coords r).domRestrict (chamber r))
    ⟨chamber_injective r, fun x => ⟨fill x, coords_fill x⟩⟩

private def quotientChart (r : PairSigns m) :
    (lie r ⧸ torus r) ≃ₗ[ℂ] (Roots r → ℂ) × (Roots r → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (ker_both r).symm).trans
    ((both r).quotKerEquivOfSurjective (both_surjective r))

private lemma quotientChart_mk (X : lie r) :
    quotientChart r (Submodule.Quotient.mk X) = both r X := by
  rw [quotientChart, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

private lemma coord_weight (a : Points m) (k : Roots r) :
    (weight a (row k.val) / weight a (col k.val)).val = values r a k := by
  rcases k with ⟨(p | p) | i, e⟩
  · rfl
  · simp [row, col, weight, values, orbitValue, div_eq_mul_inv, mul_comm]
  · simp [row, col, weight, values, orbitValue, div_eq_mul_inv, sq]

private lemma trans_adjoint (a : Points m) (X : lie r) :
    trans r (adjoint r a X) = adjoint r a⁻¹ (trans r X) := by
  have hw (i : Axes m) : weight a⁻¹ i = (weight a i)⁻¹ := by cases i <;> rfl
  apply Subtype.ext
  ext i j
  change (weight a j / weight a i).val * X.val j i =
    (weight a⁻¹ i / weight a⁻¹ j).val * X.val j i
  rw [hw, hw, inv_div_inv]

private def diagDiff (r : PairSigns m) (a : Points m) : Module.End ℂ (Roots r → ℂ) :=
  LinearMap.pi fun k => (LinearMap.mulLeft ℂ (1 - values r a k)).comp (LinearMap.proj k)

private lemma coords_sub_adjoint (a : Points m) (X : lie r) :
    coords r (X - adjoint r a X) = diagDiff r a (coords r X) := by
  rw [map_sub]
  funext k
  change coords r X k - (weight a (row k.val) / weight a (col k.val)).val * coords r X k =
    (1 - values r a k) * coords r X k
  rw [coord_weight, sub_mul, one_mul]

private lemma det_diagDiff (r : PairSigns m) (a : Points m) :
    LinearMap.det (diagDiff r a) = denominator (values r a) := by
  rw [diagDiff, LinearMap.det_pi (fun k => LinearMap.mulLeft ℂ (1 - values r a k))]
  simp only [LinearMap.det_mulLeft, denominator]

private lemma det_in_chart {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W) (f : Module.End ℂ V) (g : Module.End ℂ W)
    (h : ∀ x, e (f x) = g (e x)) : LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  apply LinearMap.ext
  intro y
  change e (f (e.symm y)) = g y
  rw [h, e.apply_symm_apply]

private lemma chamber_formula (r : PairSigns m) (a : Points m) :
    chamberDet r a = denominator (values r a) := by
  refine (det_in_chart (V := ↥(chamber r)) (chamberChart r) (chamberDifference r a)
    (diagDiff r a) ?_).trans (det_diagDiff r a)
  intro X
  exact coords_sub_adjoint a X.val

private lemma quotient_formula (r : PairSigns m) (a : Points m) :
    lieDet r a = denominator (values r a) * denominator (values r a⁻¹) := by
  let g := LinearMap.prodMap (diagDiff r a) (diagDiff r a⁻¹)
  have hd : LinearMap.det g = denominator (values r a) * denominator (values r a⁻¹) := by
    rw [LinearMap.det_prodMap, det_diagDiff, det_diagDiff]
  unfold lieDet quotientDet
  refine (det_in_chart (quotientChart r) _ g ?_).trans hd
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro X
  rw [LinearMap.sub_apply, LinearMap.id_apply, Submodule.mapQ_apply, map_sub,
    quotientChart_mk, quotientChart_mk, ← map_sub, both_apply, both_apply,
    map_sub (trans r), trans_adjoint, coords_sub_adjoint, coords_sub_adjoint]
  rfl

end EllipticConnected

open EllipticConnected

/-- The chamber and torus quotient determinants on the two ordinary sign blocks. -/
theorem realEllipticConnected : RealEllipticConnectedStatement := by
  intro m r a
  exact ⟨chamber_formula r a, quotient_formula r a⟩

end Langlands.Endoscopy.Real

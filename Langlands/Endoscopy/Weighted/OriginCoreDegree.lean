import Langlands.Endoscopy.Weighted.OriginCoreIwasawa

/-! # Degree induction for the support property at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Langlands.GroupScheme.Lie.FieldLie Matrix

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] affineBaseChange rootsFinite

/-- By Cramer's rule, if a square matrix over the valuation ring of the separable closure
has a determinant of valuation zero, then every vector with integral image is integral. -/
theorem integral_of_mulVec {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S K)
    (hM : ∀ i j, 0 ≤ ord (M i j)) (hdet : ord M.det = 0) (s : S → K)
    (hs : ∀ i, 0 ≤ ord ((M *ᵥ s) i)) (i : S) : 0 ≤ ord (s i) := by
  let O : Subring K :=
    { carrier := {x | 0 ≤ ord x}
      mul_mem' := fun {x y} hx hy => by
        show 0 ≤ ord (x * y)
        rw [AddValuation.map_mul]
        exact add_nonneg hx hy
      one_mem' := by
        show 0 ≤ ord 1
        simp
      add_mem' := fun {x y} hx hy => by
        show 0 ≤ ord (x + y)
        exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
      zero_mem' := by
        show 0 ≤ ord 0
        simp
      neg_mem' := fun {x} hx => by
        show 0 ≤ ord (-x)
        rw [AddValuation.map_neg]
        exact hx }
  let M' : Matrix S S O := fun i j => ⟨M i j, hM i j⟩
  have hMM : M = M'.map O.subtype := by
    ext i j
    rfl
  have hadj (i j : S) : 0 ≤ ord (M.adjugate i j) := by
    have h : M.adjugate = M'.adjugate.map O.subtype := by
      rw [hMM]
      exact (RingHom.map_adjugate O.subtype M').symm
    rw [h]
    exact (M'.adjugate i j).2
  have key : M.det • s = M.adjugate *ᵥ (M *ᵥ s) := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have h1 : (∑ j, M.adjugate i j * (M *ᵥ s) j) ∈ O :=
    O.sum_mem fun j _ => O.mul_mem (hadj i j) (hs j)
  have h2 : 0 ≤ ord ((M.det • s) i) := by
    rw [key]
    exact h1
  rwa [Pi.smul_apply, smul_eq_mul, AddValuation.map_mul, hdet, zero_add] at h2

theorem Chart.adjoint_apply_inv_apply (g : GeometricLie.Points K C.G)
    (X : Additive (lieKernel C.G K)) : adjoint C.G K g (adjoint C.G K g⁻¹ X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem Chart.adjoint_inv_apply_apply (g : GeometricLie.Points K C.G)
    (X : Additive (lieKernel C.G K)) : adjoint C.G K g⁻¹ (adjoint C.G K g X) = X := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem Chart.coord_root_self (b : R) : Denominator.rootCoord C b (C.root b) = 1 := by
  classical
  rw [Denominator.rootCoord_apply, Denominator.expand_symm_root]
  exact Pi.single_eq_same _ _

theorem Chart.coord_root_ne {b b' : R} (h : b' ≠ b) : Denominator.rootCoord C b' (C.root b) = 0 := by
  classical
  rw [Denominator.rootCoord_apply, Denominator.expand_symm_root]
  exact Pi.single_eq_of_ne h _

theorem Chart.coord_nonneg {X : Additive (lieKernel C.G K)} (hX : C.splitBound 0 0 X) (b : R) :
    0 ≤ ord (Denominator.rootCoord C b X) := by
  have h := hX.2 b
  rw [Chart.rootDepth_zero] at h
  rw [Denominator.rootCoord_apply]
  simpa using h

/-- A vector concentrated in a nonzero `θ`-degree `j` is the combination of the root vectors of
that degree with its chart coordinates. -/
theorem Chart.eq_sum_of_mem_deg {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ} (hj : j ≠ 0)
    {X : Additive (lieKernel C.G K)} (hX : X ∈ C.deg θ j) :
    X = ∑ b : {b : R // θ (D.datum.root b) = j}, Denominator.rootCoord C b.1 X • C.root b.1 := by
  obtain ⟨h1, h2⟩ := hX
  have h0 : ∑ b : {b : R // ¬ θ (D.datum.root b) = j}, (C.expand.symm X).2 b.1 • C.root b.1 =
      0 :=
    Finset.sum_eq_zero fun b _ => by rw [h2 b.1 b.2, zero_smul]
  conv_lhs => rw [C.expand_parts X]
  rw [h1 hj, Prod.mk_zero_zero, map_zero, zero_add,
    ← Fintype.sum_subtype_add_sum_subtype (fun b : R => θ (D.datum.root b) = j), h0, add_zero]
  rfl

/-- If a vector of `θ`-degree zero differs by a vector of positive degree from an integral
vector, then it is integral. -/
theorem Chart.splitBound_of_deg_zero {θ : D.X →ₗ[ℤ] ℤ} {Y W : Additive (lieKernel C.G K)}
    (hY : Y ∈ C.deg θ 0) (hWY : W - Y ∈ C.above θ 1) (hW : C.splitBound 0 0 W) :
    C.splitBound 0 0 Y := by
  obtain ⟨hY1, hY2⟩ := hY
  obtain ⟨h1, h2⟩ := hWY
  have e1 : (C.expand.symm Y).1 = (C.expand.symm W).1 := by
    have h := h1 one_pos
    rw [map_sub, Prod.fst_sub, sub_eq_zero] at h
    exact h.symm
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [e1]
    exact hW.1 χ
  · by_cases ha : θ (D.datum.root a) < 1
    · have h := h2 a ha
      rw [map_sub, Prod.snd_sub, Pi.sub_apply, sub_eq_zero] at h
      rw [← h]
      exact hW.2 a
    · rw [hY2 a (by omega), AddValuation.map_zero]
      exact le_top

/-- Up to terms deeper by twice the degree of its root, a root element of nonnegative degree acts
by the identity plus its parameter times the bracket with its root vector. -/
theorem Chart.RootElements.adjoint_sub_linear_mem_above (e : C.RootElements)
    (he : 1 ≤ e.degree) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ} {a : R} (ha : 0 ≤ θ (D.datum.root a)) (s : K)
    {X : Additive (lieKernel C.G K)} (hX : X ∈ C.above θ j) :
    adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) X - X - s • ⁅C.root a, X⁆ ∈
      C.above θ (j + 2 * θ (D.datum.root a)) := by
  obtain ⟨d, hd⟩ : ∃ d, e.degree = d + 1 := ⟨e.degree - 1, by omega⟩
  rw [e.expansion, hd, Finset.sum_range_succ', Finset.sum_range_succ', pow_zero, one_smul,
    e.coeff_zero, Module.End.one_apply, zero_add, pow_one, e.coeff_one, add_sub_cancel_right,
    add_sub_cancel_right]
  refine Submodule.sum_mem _ fun n _ =>
    Submodule.smul_mem _ _ (Chart.above_mono ?_ (e.coeff_above a (n + 1 + 1) hX))
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) n) ha]

/-- Up to terms deeper by twice the common degree, an ordered product of root elements of one
nonnegative degree acts by the identity plus the sum of the first-order terms. -/
theorem Chart.RootElements.prod_sub_linear_mem_above (e : C.RootElements) (he : 1 ≤ e.degree)
    {θ : D.X →ₗ[ℤ] ℤ} {m : ℤ} (hm : 0 ≤ m) (σ : R → K) :
    ∀ l : List R, (∀ a ∈ l, θ (D.datum.root a) = m) →
      ∀ {j : ℤ} {X : Additive (lieKernel C.G K)}, X ∈ C.above θ j →
        adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod X - X -
            (l.map fun a => σ a • ⁅C.root a, X⁆).sum ∈ C.above θ (j + 2 * m)
  | [], _, j, X, _ => by simp
  | a :: l, hl, j, X, hX => by
    have ha := hl a List.mem_cons_self
    have hl' : ∀ b ∈ l, θ (D.datum.root b) = m := fun b hb => hl b (List.mem_cons_of_mem a hb)
    have ih := prod_sub_linear_mem_above e he hm σ l hl' hX
    set V := adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod X
      with hVdef
    have hVX : V - X ∈ C.above θ (j + m) :=
      e.prod_sub_mem_above hm σ l (fun b hb => (hl' b hb).ge) hX
    have hV : V ∈ C.above θ j := by
      have h := Submodule.add_mem _ (Chart.above_mono (j := j) (j' := j + m) (by omega) hVX) hX
      rwa [sub_add_cancel] at h
    have h1 := e.adjoint_sub_linear_mem_above he (a := a) (by omega) (σ a) hV
    rw [ha] at h1
    have h2 : ⁅C.root a, V - X⁆ ∈ C.above θ (j + 2 * m) := by
      rw [← e.coeff_one]
      have h := e.coeff_above a 1 hVX
      rw [ha, Nat.cast_one, one_mul] at h
      exact Chart.above_mono (by omega) h
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ← hVdef, List.map_cons,
      List.sum_cons]
    have hsplit : adjoint C.G K (e.elem a (Multiplicative.ofAdd (σ a))) V - X -
        (σ a • ⁅C.root a, X⁆ + (l.map fun a => σ a • ⁅C.root a, X⁆).sum) =
        (adjoint C.G K (e.elem a (Multiplicative.ofAdd (σ a))) V - V - σ a • ⁅C.root a, V⁆) +
          σ a • ⁅C.root a, V - X⁆ + (V - X - (l.map fun a => σ a • ⁅C.root a, X⁆).sum) := by
      rw [lie_sub, smul_sub]
      abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)) ih

/-- The inverse of an ordered product of root elements of degrees at least `m ≥ 0` moves a
vector of the filtration by a vector deeper by `m`. -/
theorem Chart.RootElements.prod_inv_sub_mem_above (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ}
    {m : ℤ} (hm : 0 ≤ m) (σ : R → K) (l : List R) (hl : ∀ a ∈ l, m ≤ θ (D.datum.root a))
    {j : ℤ} {X : Additive (lieKernel C.G K)} (hX : X ∈ C.above θ j) :
    adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod⁻¹ X - X ∈
      C.above θ (j + m) := by
  rw [e.prod_inv]
  exact e.prod_sub_mem_above hm (fun a => -σ a) l.reverse
    (fun a ha => hl a (List.mem_reverse.1 ha)) hX

/-- The inverse of an ordered product of root elements of degree zero preserves each
`θ`-degree. -/
theorem Chart.RootElements.prod_inv_mem_deg (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} (σ : R → K)
    (l : List R) (hl : ∀ a ∈ l, θ (D.datum.root a) = 0) {j : ℤ}
    {X : Additive (lieKernel C.G K)} (hX : X ∈ C.deg θ j) :
    adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod⁻¹ X ∈
      C.deg θ j := by
  rw [e.prod_inv]
  exact e.prod_mem_deg (fun a => -σ a) l.reverse (fun a ha => hl a (List.mem_reverse.1 ha)) hX

/-- Up to terms deeper by twice the common degree, the inverse of an ordered product of root
elements of one nonnegative degree acts by the identity minus the sum of the first-order
terms. -/
theorem Chart.RootElements.prod_inv_sub_linear_mem_above (e : C.RootElements)
    (he : 1 ≤ e.degree) {θ : D.X →ₗ[ℤ] ℤ} {m : ℤ} (hm : 0 ≤ m) (σ : R → K) (l : List R)
    (hl : ∀ a ∈ l, θ (D.datum.root a) = m) {j : ℤ} {X : Additive (lieKernel C.G K)}
    (hX : X ∈ C.above θ j) :
    adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod⁻¹ X - X +
      (l.map fun a => σ a • ⁅C.root a, X⁆).sum ∈ C.above θ (j + 2 * m) := by
  have hs : ∀ l' : List R, (l'.reverse.map fun a => (-σ a) • ⁅C.root a, X⁆).sum =
      -(l'.map fun a => σ a • ⁅C.root a, X⁆).sum := by
    intro l'
    induction l' with
    | nil => simp
    | cons a l' ih =>
      rw [List.reverse_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, neg_smul]
      abel
  have h := e.prod_sub_linear_mem_above he hm (fun a => -σ a) l.reverse
    (fun a ha => hl a (List.mem_reverse.1 ha)) hX
  beta_reduce at h
  rw [hs, sub_neg_eq_add] at h
  rwa [e.prod_inv]

/-- An ordered product of root elements of roots vanishing on a toral vector fixes it. -/
theorem Chart.RootElements.prod_adjoint_toral (e : C.RootElements) {T : ToralPoint D K}
    (σ : R → K) : ∀ l : List R, (∀ a ∈ l, T (D.datum.root a) = 0) →
      adjoint C.G K (l.map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod
        (C.expand (T, 0)) = C.expand (T, 0)
  | [], _ => by simp
  | a :: l, hl => by
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      prod_adjoint_toral e σ l (fun b hb => hl b (List.mem_cons_of_mem a hb)),
      e.adjoint_toral (hl a List.mem_cons_self)]

/-- Root elements of expansion degree zero act trivially. -/
theorem Chart.RootElements.adjoint_elem_of_degree_zero (e : C.RootElements) (he : e.degree = 0)
    (a : R) (s : K) (X : Additive (lieKernel C.G K)) :
    adjoint C.G K (e.elem a (Multiplicative.ofAdd s)) X = X := by
  rw [e.expansion, he]
  simp [e.coeff_zero]

theorem Chart.RootElements.elem_mem_of_degree_zero (e : C.RootElements) (he : e.degree = 0)
    (a : R) (s : K) : e.elem a (Multiplicative.ofAdd s) ∈ C.splitStabilizer 0 := by
  intro d X
  rw [e.adjoint_elem_of_degree_zero he]

variable (C) in
/-- The matrix, in chart coordinates, of the bracket with `Y` on the root vectors of
`θ`-degree `j`. -/
def Chart.bracketMatrix (θ : D.X →ₗ[ℤ] ℤ) (j : ℤ) (Y : Additive (lieKernel C.G K)) :
    Matrix {b : R // θ (D.datum.root b) = j} {b : R // θ (D.datum.root b) = j} K :=
  Matrix.of fun b' b => Denominator.rootCoord C b'.1 ⁅Y, C.root b.1⁆

/-- The bracket matrix of an integral vector has integral entries. -/
theorem Chart.RootElements.bracketMatrix_nonneg (e : C.RootElements) {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ}
    {Y : Additive (lieKernel C.G K)} (hY : C.splitBound 0 0 Y)
    (b' b : {b : R // θ (D.datum.root b) = j}) : 0 ≤ ord (C.bracketMatrix θ j Y b' b) := by
  have h := C.coord_nonneg (e.integral b.1 1 hY) b'.1
  rw [e.coeff_one, ← lie_skew, map_neg, AddValuation.map_neg] at h
  exact h

open scoped Classical in
/-- If a point preserves the vectors of `θ`-degree `j ≠ 0`, then the bracket matrix on that
degree of the conjugate by its inverse of a toral vector has the determinant of the bracket
with the toral vector itself: the product of its values on the roots of that degree. -/
theorem Chart.det_bracketMatrix_adjoint {θ : D.X →ₗ[ℤ] ℤ} {j : ℤ} (hj : j ≠ 0)
    (T : ToralPoint D K) (u : GeometricLie.Points K C.G)
    (hu : ∀ X ∈ C.deg θ j, adjoint C.G K u X ∈ C.deg θ j) :
    (C.bracketMatrix θ j (adjoint C.G K u⁻¹ (C.expand (T, 0)))).det =
      ∏ b : {b : R // θ (D.datum.root b) = j}, T (D.datum.root b.1) := by
  obtain ⟨P', hP'⟩ : ∃ P' : Matrix {b : R // θ (D.datum.root b) = j}
      {b : R // θ (D.datum.root b) = j} K,
      ∀ b' b, P' b' b = Denominator.rootCoord C b'.1 (adjoint C.G K u⁻¹ (C.root b.1)) :=
    ⟨Matrix.of fun b' b => Denominator.rootCoord C b'.1 (adjoint C.G K u⁻¹ (C.root b.1)), fun _ _ => rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q : Matrix {b : R // θ (D.datum.root b) = j}
      {b : R // θ (D.datum.root b) = j} K,
      ∀ b' b, Q b' b = Denominator.rootCoord C b'.1 (adjoint C.G K u (C.root b.1)) :=
    ⟨Matrix.of fun b' b => Denominator.rootCoord C b'.1 (adjoint C.G K u (C.root b.1)), fun _ _ => rfl⟩
  have hroot (b : {b : R // θ (D.datum.root b) = j}) : C.root b.1 ∈ C.deg θ j := by
    have h := (C.hasWeight_root b.1).mem_deg (θ := θ)
    rwa [b.2] at h
  have hQ (b : {b : R // θ (D.datum.root b) = j}) : adjoint C.G K u (C.root b.1) =
      ∑ b'' : {b : R // θ (D.datum.root b) = j}, Q b'' b • C.root b''.1 := by
    simp only [hQ']
    exact C.eq_sum_of_mem_deg hj (hu _ (hroot b))
  have hPQ : P' * Q = 1 := by
    refine Matrix.ext fun b' b => ?_
    have h := congrArg (fun X => Denominator.rootCoord C b'.1 (adjoint C.G K u⁻¹ X)) (hQ b)
    simp only [Chart.adjoint_inv_apply_apply, map_sum, map_smul, smul_eq_mul] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ b'', P' b' b'' * Q b'' b =
        ∑ b'', Q b'' b * Denominator.rootCoord C b'.1 (adjoint C.G K u⁻¹ (C.root b''.1)) :=
      Finset.sum_congr rfl fun b'' _ => by rw [hP', mul_comm]
    rw [hsum, ← h]
    split_ifs with hb
    · rw [hb]
      exact C.coord_root_self _
    · exact C.coord_root_ne fun h' => hb (Subtype.ext h')
  have hA : C.bracketMatrix θ j (adjoint C.G K u⁻¹ (C.expand (T, 0))) =
      P' * Matrix.diagonal (fun b : {b : R // θ (D.datum.root b) = j} => T (D.datum.root b.1)) *
        Q := by
    refine Matrix.ext fun b' b => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    have e1 : ⁅adjoint C.G K u⁻¹ (C.expand (T, 0)), C.root b.1⁆ =
        adjoint C.G K u⁻¹ ⁅C.expand (T, 0), adjoint C.G K u (C.root b.1)⁆ := by
      rw [Lie.adjoint_lie, Chart.adjoint_inv_apply_apply]
    show Denominator.rootCoord C b'.1 ⁅adjoint C.G K u⁻¹ (C.expand (T, 0)), C.root b.1⁆ = _
    rw [e1, hQ b, lie_sum]
    simp only [lie_smul, C.lie_expand_toral_root, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun b'' _ => ?_
    rw [hP']
    ring
  rw [hA, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have h1 : P'.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  calc P'.det * (∏ b : {b : R // θ (D.datum.root b) = j}, T (D.datum.root b.1)) * Q.det
      = (∏ b : {b : R // θ (D.datum.root b) = j}, T (D.datum.root b.1)) * (P'.det * Q.det) := by
        ring
    _ = _ := by rw [h1, mul_one]

variable (R) in
/-- The roots of `θ`-degree `m`, in some order. -/
def degList (θ : D.X →ₗ[ℤ] ℤ) (m : ℤ) : List R :=
  (Finset.univ.filter fun b : R => θ (D.datum.root b) = m).toList

theorem mem_degList {θ : D.X →ₗ[ℤ] ℤ} {m : ℤ} {b : R} :
    b ∈ degList R θ m ↔ θ (D.datum.root b) = m := by
  simp [degList]

theorem nodup_degList {θ : D.X →ₗ[ℤ] ℤ} {m : ℤ} : (degList R θ m).Nodup :=
  Finset.nodup_toList _

variable (R) in
/-- The roots of `θ`-degrees `k, …, k + n - 1`, listed by decreasing degree. -/
def bandList (θ : D.X →ₗ[ℤ] ℤ) (k n : ℕ) : List R :=
  (List.range' k n).reverse.flatMap fun m : ℕ => degList R θ (m : ℤ)

theorem mem_bandList {θ : D.X →ₗ[ℤ] ℤ} {k n : ℕ} {b : R} :
    b ∈ bandList R θ k n ↔ (k : ℤ) ≤ θ (D.datum.root b) ∧ θ (D.datum.root b) < k + n := by
  unfold bandList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, h3⟩
    rw [List.mem_reverse, List.mem_range'_1] at hm
    rw [mem_degList] at h3
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(θ (D.datum.root b)).toNat, ?_, ?_⟩
    · rw [List.mem_reverse, List.mem_range'_1]
      omega
    · rw [mem_degList]
      omega

theorem bandList_succ {θ : D.X →ₗ[ℤ] ℤ} {k n : ℕ} :
    bandList R θ k (n + 1) = bandList R θ (k + 1) n ++ degList R θ k := by
  simp [bandList, List.range'_succ, List.flatMap_append]

theorem nodup_bandList {θ : D.X →ₗ[ℤ] ℤ} {k n : ℕ} : (bandList R θ k n).Nodup := by
  induction n generalizing k with
  | zero => simp [bandList]
  | succ n ih =>
    rw [bandList_succ]
    refine List.Nodup.append ih nodup_degList ?_
    intro b hb1 hb2
    rw [mem_bandList] at hb1
    rw [mem_degList] at hb2
    omega

open scoped Classical in
/-- **Degree induction.** Let `Y` be an integral vector of `θ`-degree zero whose bracket
matrices in all positive degrees have determinants of valuation zero. If the inverse of an
ordered product of root elements along the roots of degrees `k, …, k + n - 1` (`k ≥ 1`), listed
by decreasing degree, carries `Y` to an integral vector, then all parameters of the product are
integral. -/
theorem Chart.RootElements.integral_of_band (e : C.RootElements) (he : 1 ≤ e.degree)
    {θ : D.X →ₗ[ℤ] ℤ} {Y : Additive (lieKernel C.G K)} (hY0 : Y ∈ C.deg θ 0)
    (hdet : ∀ j : ℤ, 0 < j → ord (C.bracketMatrix θ j Y).det = 0)
    (hY : C.splitBound 0 0 Y) :
    ∀ (n k : ℕ), 1 ≤ k → ∀ σ : R → K,
      C.splitBound 0 0 (adjoint C.G K
        ((bandList R θ k n).map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod⁻¹ Y) →
      ∀ b ∈ bandList R θ k n, 0 ≤ ord (σ b) := by
  intro n
  induction n with
  | zero =>
    intro k _ σ _ b hb
    simp [bandList] at hb
  | succ n ih =>
    intro k hk σ hW
    set QA := ((bandList R θ (k + 1) n).map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod
      with hQA
    set Qk := ((degList R θ k).map fun a => e.elem a (Multiplicative.ofAdd (σ a))).prod
      with hQk
    have hQ : ((bandList R θ k (n + 1)).map fun a =>
        e.elem a (Multiplicative.ofAdd (σ a))).prod = QA * Qk := by
      rw [bandList_succ, List.map_append, List.prod_append]
    rw [hQ, mul_inv_rev, map_mul, Module.End.mul_apply] at hW
    have hY0' : Y ∈ C.above θ 0 := C.deg_le_above (le_refl 0) hY0
    -- the higher factor moves `Y` by a vector of degree at least `k + 1`
    have hE : adjoint C.G K QA⁻¹ Y - Y ∈ C.above θ (k + 1) := by
      have h := e.prod_inv_sub_mem_above (m := (k : ℤ) + 1) (by omega) σ
        (bandList R θ (k + 1) n) (fun a ha => by
          have := (mem_bandList.1 ha).1
          push_cast at this
          exact this) hY0'
      rwa [zero_add] at h
    set E := adjoint C.G K QA⁻¹ Y - Y with hEdef
    -- the factor of degree `k` acts on `Y` by its first-order terms up to degree `2k`
    have hlin := e.prod_inv_sub_linear_mem_above he (m := (k : ℤ)) (by omega) σ (degList R θ k)
      (fun a ha => mem_degList.1 ha) hY0'
    have hEk := e.prod_inv_sub_mem_above (m := (k : ℤ)) (by omega) σ (degList R θ k)
      (fun a ha => (mem_degList.1 ha).ge) hE
    set S := ((degList R θ k).map fun a => σ a • ⁅C.root a, Y⁆).sum with hSdef
    set W := adjoint C.G K Qk⁻¹ (adjoint C.G K QA⁻¹ Y) with hWdef
    have hrest : adjoint C.G K Qk⁻¹ Y - Y + S + (adjoint C.G K Qk⁻¹ E - E) + E ∈
        C.above θ (k + 1) := by
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) hE
      · exact Chart.above_mono (by omega) hlin
      · exact Chart.above_mono (by omega) hEk
    have hWdecomp : W = Y - S + (adjoint C.G K Qk⁻¹ Y - Y + S + (adjoint C.G K Qk⁻¹ E - E) + E) := by
      have hAY : adjoint C.G K QA⁻¹ Y = Y + E := by rw [hEdef]; abel
      rw [hWdef, hAY, map_add]
      abel
    have hSsum : S = ∑ b : {b : R // θ (D.datum.root b) = k}, σ b.1 • ⁅C.root b.1, Y⁆ := by
      rw [hSdef, degList, Finset.sum_map_toList]
      exact Finset.sum_subtype _ (fun b => by simp) _
    have hv : (fun b' : {b : R // θ (D.datum.root b) = k} => Denominator.rootCoord C b'.1 W) =
        C.bracketMatrix θ k Y *ᵥ fun b => σ b.1 := by
      funext b'
      have hR := hrest.2 b'.1 (by rw [b'.2]; omega)
      have hY' : Denominator.rootCoord C b'.1 Y = 0 := hY0.2 b'.1 (by rw [b'.2]; omega)
      rw [← Denominator.rootCoord_apply] at hR
      rw [hWdecomp, map_add, map_sub, hY', hR, hSsum, map_sum]
      simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Chart.bracketMatrix,
        Matrix.of_apply]
      rw [zero_sub, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← lie_skew, map_neg]
      ring
    have hσk : ∀ b : {b : R // θ (D.datum.root b) = k}, 0 ≤ ord (σ b.1) := by
      intro b
      refine integral_of_mulVec (C.bracketMatrix θ k Y) (e.bracketMatrix_nonneg hY)
        (hdet k (by omega)) (fun b => σ b.1) (fun b' => ?_) b
      rw [← hv]
      exact C.coord_nonneg hW b'.1
    have hQkmem : Qk ∈ C.splitStabilizer 0 := by
      rw [hQk]
      refine Subgroup.list_prod_mem _ fun g hg => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hg
      exact e.elem_mem a (hσk ⟨a, mem_degList.1 ha⟩)
    have hA : C.splitBound 0 0 (adjoint C.G K QA⁻¹ Y) := by
      have h := (hQkmem 0 W).2 hW
      rwa [hWdef, Chart.adjoint_apply_inv_apply] at h
    have hhigh := ih (k + 1) (by omega) σ hA
    intro b hb
    rw [bandList_succ, List.mem_append] at hb
    rcases hb with hb | hb
    · exact hhigh b hb
    · exact hσk ⟨b, mem_degList.1 hb⟩

end Langlands.Endoscopy.Weighted.Facet

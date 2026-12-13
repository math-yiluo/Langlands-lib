import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixRoots

/-! # Identifying the data of an arbitrary matrix root system

See `PrincipalSeriesRootIdentification.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} (R : RootData T)

/-- In a finite Weyl group two reflection formulas for the same root give the same coroot.
Their product is a translation on the affine hyperplane where the root is two. -/
theorem PrincipalSeries.RootData.coroot_unique [Finite B.W] (i : Fin R.count) (x : B.W)
    (v : T.Lattice) (hv : R.root i v = 2)
    (hx : ∀ τ, (R.action x (Multiplicative.ofAdd τ)).toAdd = τ - R.root i τ • v) :
    R.coroot i = v := by
  let w := x * R.reflection i
  let d := v - R.coroot i
  have hd : R.root i d = 0 := by rw [map_sub, R.coroot_pairing, hv, sub_self]
  have hs (τ : T.Lattice) : (R.action w (Multiplicative.ofAdd τ)).toAdd = τ + R.root i τ • d := by
    rw [show w = x * R.reflection i from rfl, map_mul, MulAut.mul_apply]
    have h := hx (R.action (R.reflection i) (Multiplicative.ofAdd τ)).toAdd
    rw [ofAdd_toAdd, R.root_reflection, R.reflection_action] at h
    rw [h, neg_smul, sub_neg_eq_add, show d = v - R.coroot i from rfl, smul_sub]
    abel
  have hp (m : ℕ) : (R.action (w ^ m) (Multiplicative.ofAdd v)).toAdd =
      v + ((m : ℤ) * 2) • d := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply]
      have h := hs (R.action (w ^ m) (Multiplicative.ofAdd v)).toAdd
      rw [ofAdd_toAdd, ih, map_add, map_zsmul, hd, smul_zero, add_zero, hv] at h
      rw [h, Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]
  have h := hp (Nat.card B.W)
  rw [pow_card_eq_one', map_one, MulAut.one_apply, toAdd_ofAdd,
    left_eq_add] at h
  have hne : (Nat.card B.W : ℤ) * 2 ≠ 0 := by have := Nat.card_pos (α := B.W); positivity
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hne : d = 0)).symm

namespace SimilitudeModel.MatrixChart

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} (M : C.MatrixChart B)
  {P : Option (StandardLeviShape C.unitary)}

/-- Valuation equivariance determines the action on the entire lattice. -/
theorem action_eq_latticeAction : R.action = M.latticeAction T := by
  apply MonoidHom.ext
  intro x
  apply MulEquiv.ext
  intro τ
  rw [← T.valuation_uniformizer τ, M.latticeAction_valuation, R.valuation_equivariant]

/-- Identify the coroot in any root data once the matrix representative of the reflection
is available. -/
theorem coroot_eq_entryCoroot {i : Fin R.count} {e : C.MatrixEntry}
    (he : e.2.1 ≠ e.2.2) (hm : ¬ C.IsMiddleEntry e) (hr : R.root i = M.entryWeightHom T e)
    {x : B.W} (hx : M.model.weylPerm x = C.entryReflectionFamily e) :
    R.coroot i = M.entryCoroot T e := by
  let _ : Finite B.W := Finite.of_injective _ M.model.weylPerm_injective
  apply R.coroot_unique i x
  · rw [hr, M.entryWeightHom_entryCoroot T e he hm]
  · rw [hr, action_eq_latticeAction R M]
    exact M.latticeAction_entryReflectionFamily T he hm hx

/-- A positive weight is indexed exactly when neither endpoint is fixed. -/
theorem exists_root_iff_of_positive (hR : C.HasMatrixRootData T R M.incl P)
    {e : C.MatrixEntry} (he : C.IsPositiveEntry P e) :
    (∃ i, R.root i = M.entryWeightHom T e) ↔ ¬ C.IsMiddleEntry e := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  have hR' := hR
  obtain ⟨_, _, hc, hmax, _⟩ := hR
  constructor
  · rintro ⟨i, hi⟩ hm
    obtain ⟨f, hf, h⟩ := M.exists_double_of_middle T P he hm
    apply hmax i f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.1⟩)
    rw [hi]
    exact h
  · intro hm
    obtain ⟨i, hi | ⟨_, _, hi⟩⟩ := hc e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    · exact ⟨i, AddMonoidHom.ext (congrFun hi)⟩
    · obtain ⟨f, hf, h⟩ := M.exists_entry_root T R hR' i
      rw [h] at hi
      exact (hm (M.long_middle_of_double T hf.1.ne he.1.ne hi).2.1).elim

/-- Every index of the given root data has a positive nonmiddle representative. -/
theorem exists_rootEntry (hR : C.HasMatrixRootData T R M.incl P) (i : Fin R.count) :
    ∃ e, C.IsRootEntry P e ∧ R.root i = M.entryWeightHom T e := by
  obtain ⟨e, he, hi⟩ := M.exists_entry_root T R hR i
  have h : R.root i = M.entryWeightHom T e := AddMonoidHom.ext (congrFun hi)
  exact ⟨e, ⟨he, (exists_root_iff_of_positive R M hR he).mp ⟨i, h⟩⟩, h⟩

/-- Choose a matrix entry of a given positive root. The other possible choice is its mirror. -/
def rootEntry (hR : C.HasMatrixRootData T R M.incl P) (i : Fin R.count) : C.MatrixEntry :=
  (exists_rootEntry R M hR i).choose

theorem rootEntry_spec (hR : C.HasMatrixRootData T R M.incl P) (i : Fin R.count) :
    C.IsRootEntry P (rootEntry R M hR i) ∧
      R.root i = M.entryWeightHom T (rootEntry R M hR i) := (exists_rootEntry R M hR i).choose_spec

private def halfCount : RankOneKind → ℕ
  | .reduced _ => 0
  | .multipliable f => 4 * f

private theorem kind_eq {a b : RankOneKind} (hp : 0 < a.residueDegree)
    (hr : 2 * b.residueDegree = 2 * a.residueDegree) (hh : halfCount b = halfCount a) :
    a = b := by
  cases a <;> cases b <;> simp [halfCount, RankOneKind.residueDegree] at * <;> omega

/-- The weighted counts determine the entire rank-one type. -/
theorem kind_eq_entryKind (hR : C.HasMatrixRootData T R M.incl P) (D : C.EntryDegrees T.q)
    {i : Fin R.count} {e : C.MatrixEntry} (he : C.IsPositiveEntry P e)
    (hr : R.root i = M.entryWeightHom T e) : R.kind i = entryKind D M T P e := by
  classical
  obtain ⟨d, hd, _, _, hcount⟩ := hR
  have heq : d = D.degree := funext fun w =>
    Nat.pow_right_injective T.one_lt_q ((hd w).symm.trans (D.card_eq w))
  subst d
  obtain ⟨h₁, h₂⟩ := hcount i
  rw [hr] at h₁ h₂
  have h₃ := (degreeSum_root D M T P he).symm.trans h₁
  have h₄ := (degreeSum_half D M T P he).symm.trans h₂
  exact kind_eq (R.positive_degree i) h₃ h₄

end SimilitudeModel.MatrixChart

end Langlands.BaseChange.Unitary

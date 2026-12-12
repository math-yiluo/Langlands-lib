import Langlands.BaseChange.Unitary.PrincipalSeriesEntryWeights
import Langlands.BaseChange.Unitary.PrincipalSeriesPermutationRepresentatives

/-! # Reflections of the diagonal similitude torus

See `PrincipalSeriesEntryReflections.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

open Classical in
/-- The reflection for an entry with no fixed endpoint. It interchanges the endpoints and
also their conjugates when the two pairs are distinct. -/
def entryReflectionPerm (e : C.MatrixEntry) : Equiv.Perm (C.unitary.W × Fin n) :=
  let a := (e.1, e.2.1)
  let b := (e.1, e.2.2)
  if C.IsLongEntry e then Equiv.swap a b
  else Equiv.swap a b * Equiv.swap (C.indexConj a) (C.indexConj b)

private theorem indexConj_eq_iff (a b : C.unitary.W × Fin n) :
    C.indexConj a = b ↔ a = C.indexConj b := by
  rw [← C.indexConj_injective.eq_iff (a := a) (b := C.indexConj b), C.indexConj_indexConj]

private theorem disjoint_entry_swaps (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) (hl : ¬ C.IsLongEntry e) :
    [(e.1, e.2.1), (e.1, e.2.2), C.indexConj (e.1, e.2.1),
      C.indexConj (e.1, e.2.2)].Nodup := by
  let a := (e.1, e.2.1)
  let b := (e.1, e.2.2)
  have hab : a ≠ b := fun h => he (congrArg Prod.snd h)
  have hlong : C.indexConj a ≠ b := hl
  have ha : C.indexConj a ≠ a := (not_or.mp hm).1
  have hb : C.indexConj b ≠ b := (not_or.mp hm).2
  have h₁ : a ≠ C.indexConj b := fun h => hlong ((C.indexConj_eq_iff _ _).mpr h)
  have h₂ : C.indexConj a ≠ C.indexConj b := fun h => hab (C.indexConj_injective h)
  change [a, b, C.indexConj a, C.indexConj b].Nodup
  simp [hab, Ne.symm ha, Ne.symm hb, h₁, Ne.symm hlong, h₂]

open Classical in
private theorem map_swap_of_eq {A X : Type*} [DecidableEq A] (f : A → X) {a b : A} (h : f a = f b) (z : A) :
    f (Equiv.swap a b z) = f z := by
  by_cases ha : z = a
  · subst z
    rw [Equiv.swap_apply_left, h]
  · by_cases hb : z = b
    · subst z
      rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

open Classical in
private theorem map_entryReflectionPerm_of_eq {X : Type*} (e : C.MatrixEntry)
    (f : C.unitary.W × Fin n → X)
    (h₁ : f (e.1, e.2.1) = f (e.1, e.2.2))
    (h₂ : f (C.indexConj (e.1, e.2.1)) = f (C.indexConj (e.1, e.2.2)))
    (z : C.unitary.W × Fin n) : f (C.entryReflectionPerm e z) = f z := by
  unfold entryReflectionPerm
  by_cases hl : C.IsLongEntry e
  · simp only [hl, ↓reduceIte]
    exact map_swap_of_eq f h₁ z
  · simp only [hl, ↓reduceIte, Equiv.Perm.mul_apply]
    rw [map_swap_of_eq f h₁, map_swap_of_eq f h₂]

theorem entryReflectionPerm_fst (e : C.MatrixEntry) (z : C.unitary.W × Fin n) :
    (C.entryReflectionPerm e z).1 = z.1 :=
  C.map_entryReflectionPerm_of_eq e Prod.fst rfl rfl z

open Classical in
/-- The entry reflection commutes with the antidiagonal involution. -/
theorem entryReflectionPerm_indexConj (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) (z : C.unitary.W × Fin n) :
    C.entryReflectionPerm e (C.indexConj z) = C.indexConj (C.entryReflectionPerm e z) := by
  let a := (e.1, e.2.1)
  let b := (e.1, e.2.2)
  by_cases hl : C.IsLongEntry e
  · simp only [entryReflectionPerm, hl, ↓reduceIte]
    have hl' : C.indexConj a = b := hl
    have hb : C.indexConj b = a := by rw [← hl', C.indexConj_indexConj]
    have hs := C.indexConj_injective.swap_apply a b z
    rw [hl', hb, Equiv.swap_comm b a] at hs
    exact hs
  · simp only [entryReflectionPerm, hl, ↓reduceIte]
    let s := Equiv.swap a b
    let s' := Equiv.swap (C.indexConj a) (C.indexConj b)
    have hcomm : s * s' = s' * s :=
      (Equiv.Perm.disjoint_swap_swap (C.disjoint_entry_swaps e he hm hl)).commute
    change (s * s') (C.indexConj z) = C.indexConj ((s * s') z)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hswap₁ : s' (C.indexConj z) = C.indexConj (s z) := C.indexConj_injective.swap_apply _ _ _
    have hswap₂ : s (C.indexConj (s z)) = C.indexConj (s' (s z)) := by
      have hh := C.indexConj_injective.swap_apply (C.indexConj a) (C.indexConj b) (s z)
      rw [C.indexConj_indexConj, C.indexConj_indexConj] at hh
      exact hh
    rw [hswap₁, hswap₂]
    exact congrArg C.indexConj (congrArg (fun σ : Equiv.Perm _ => σ z) hcomm.symm)

/-- The permutations of the components of an entry reflection. -/
def entryReflectionFamily (e : C.MatrixEntry) (w : C.unitary.W) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => (C.entryReflectionPerm e (w, i)).2) (by
    constructor
    · intro i j hij
      exact congrArg Prod.snd ((C.entryReflectionPerm e).injective
        (Prod.ext ((C.entryReflectionPerm_fst e (w, i)).trans (C.entryReflectionPerm_fst e (w, j)).symm) hij))
    · intro i
      obtain ⟨⟨v, j⟩, h⟩ := (C.entryReflectionPerm e).surjective (w, i)
      have hw : v = w := (C.entryReflectionPerm_fst e (v, j)).symm.trans
        (congrArg (fun z : C.unitary.W × Fin n => z.1) h)
      subst v
      exact ⟨j, congrArg Prod.snd h⟩)

theorem entryReflectionFamily_pair (e : C.MatrixEntry) (w : C.unitary.W) (i : Fin n) :
    (w, C.entryReflectionFamily e w i) = C.entryReflectionPerm e (w, i) :=
  Prod.ext (C.entryReflectionPerm_fst e (w, i)).symm rfl

/-- The component permutations of a reflection satisfy the unitary mirror condition. -/
theorem isMirrorFamily_entryReflectionFamily (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) : C.IsMirrorFamily (C.entryReflectionFamily e) := by
  intro w i
  have h := C.entryReflectionPerm_indexConj e he hm (w, i.rev)
  change C.entryReflectionPerm e (C.unitary.bar w, i.rev.rev) = _ at h
  rw [Fin.rev_rev, ← C.entryReflectionFamily_pair, ← C.entryReflectionFamily_pair] at h
  exact congrArg Prod.snd h

/-- A reflection in an allowed entry preserves the blocks of the standard Levi. -/
theorem entryReflectionFamily_preserves_blocks {P : Option (StandardLeviShape C.unitary)}
    {e : C.MatrixEntry} (he : C.IsPositiveEntry P e) (Q : StandardLeviShape C.unitary)
    (hQ : Q ∈ P) (w : C.unitary.W) (i : Fin n) :
    (Q.blocks w).coordinateBlock (C.entryReflectionFamily e w i) = (Q.blocks w).coordinateBlock i := by
  let f : C.unitary.W × Fin n → Σ u : C.unitary.W, Fin (Q.blocks u).length :=
    fun z => ⟨z.1, (Q.blocks z.1).coordinateBlock z.2⟩
  have h₁ : f (e.1, e.2.1) = f (e.1, e.2.2) := congrArg (Sigma.mk e.1) (he.2 Q hQ)
  have h₂ : f (C.indexConj (e.1, e.2.1)) = f (C.indexConj (e.1, e.2.2)) := by
    apply congrArg (Sigma.mk (C.unitary.bar e.1))
    change (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.1.rev =
      (Q.blocks (C.unitary.bar e.1)).coordinateBlock e.2.2.rev
    rw [Q.reverseBlocks, GeneralLinear.BlockShape.coordinateBlock_reverse_rev_eq_iff]
    exact he.2 Q hQ
  have h := C.map_entryReflectionPerm_of_eq e f h₁ h₂ (w, i)
  rw [← C.entryReflectionFamily_pair] at h
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

namespace MatrixChart

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
variable {C} {G : Type*} [Group G] [TopologicalSpace G] {B : PrincipalSeries.BorelData G}
  (M : C.MatrixChart B) (T : PrincipalSeries.TorusCoordinates B)

open Classical in
/-- The coroot for an entry with nonfixed endpoints, in diagonal lattice coordinates. -/
def entryCoroot (e : C.MatrixEntry) : T.Lattice :=
  if C.IsLongEntry e then M.basisVector T (e.1, e.2.1)
  else M.basisVector T (e.1, e.2.1) - M.basisVector T (e.1, e.2.2)

open Classical in
private theorem latticeOrd_basisVector_eq_indicator (a z : C.unitary.W × Fin n) :
    M.latticeOrd T z.1 z.2 (M.basisVector T a) =
      (if z = a then 1 else 0) - (if z = C.indexConj a then 1 else 0) := by
  rcases z with ⟨w, i⟩
  rw [M.latticeOrd_basisVector]
  simp only [C.indexConj_eq_iff (w, i) a]

open Classical in
private theorem apply_swap_sub {A : Type*} [DecidableEq A] (f : A → ℤ) {a b : A} (h : a ≠ b) (z : A) :
    f (Equiv.swap a b z) = f z - (f a - f b) *
      ((if z = a then 1 else 0) - (if z = b then 1 else 0)) := by
  by_cases ha : z = a
  · subst z
    rw [Equiv.swap_apply_left]
    simp [h]
  · by_cases hb : z = b
    · subst z
      rw [Equiv.swap_apply_right]
      simp [Ne.symm h]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      simp [ha, hb]

open Classical in
private theorem latticeOrd_entryReflectionPerm (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) (τ : T.Lattice) (z : C.unitary.W × Fin n) :
    let y := C.entryReflectionPerm e z
    M.latticeOrd T y.1 y.2 τ = M.latticeOrd T z.1 z.2 τ -
      M.entryWeightHom T e τ * M.latticeOrd T z.1 z.2 (M.entryCoroot T e) := by
  let a := (e.1, e.2.1)
  let b := (e.1, e.2.2)
  let f := fun y : C.unitary.W × Fin n => M.latticeOrd T y.1 y.2 τ
  have hab : a ≠ b := fun h => he (congrArg Prod.snd h)
  change f (C.entryReflectionPerm e z) = f z -
    (f a - f b) * M.latticeOrd T z.1 z.2 (M.entryCoroot T e)
  by_cases hl : C.IsLongEntry e
  · have hl' : C.indexConj a = b := hl
    simp only [entryReflectionPerm, entryCoroot, hl, ↓reduceIte]
    rw [apply_swap_sub f hab, M.latticeOrd_basisVector_eq_indicator T a z, hl']
  · have hl' : C.indexConj a ≠ b := hl
    have ha : a ≠ C.indexConj a := Ne.symm (not_or.mp hm).1
    have hb : b ≠ C.indexConj b := Ne.symm (not_or.mp hm).2
    have hlong : a ≠ C.indexConj b := fun h => hl' ((C.indexConj_eq_iff _ _).mpr h)
    have hfit : f (C.indexConj a) - f (C.indexConj b) = -(f a - f b) := by
      have h := C.diagonalOrd_add_mirror (M.incl (T.atUniformizer τ)) e.1 e.2.1 e.2.2
      change f a + f (C.indexConj a) = f b + f (C.indexConj b) at h
      omega
    simp only [entryReflectionPerm, entryCoroot, hl, ↓reduceIte, Equiv.Perm.mul_apply, map_sub]
    rw [apply_swap_sub f hab, apply_swap_sub f (fun h => hab (C.indexConj_injective h)), hfit,
      M.latticeOrd_basisVector_eq_indicator T a z, M.latticeOrd_basisVector_eq_indicator T b z]
    have ha' : Equiv.swap (C.indexConj a) (C.indexConj b) z = a ↔ z = a := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne ha hlong]
    have hb' : Equiv.swap (C.indexConj a) (C.indexConj b) z = b ↔ z = b := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (Ne.symm hl') hb]
    rw [if_congr ha' rfl rfl, if_congr hb' rfl rfl]
    ring

open Classical in
/-- The pairing of an entry weight with its coroot is two. -/
theorem entryWeightHom_entryCoroot (e : C.MatrixEntry) (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) : M.entryWeightHom T e (M.entryCoroot T e) = 2 := by
  let a := (e.1, e.2.1)
  let b := (e.1, e.2.2)
  have hab : a ≠ b := fun h => he (congrArg Prod.snd h)
  change M.latticeOrd T a.1 a.2 (M.entryCoroot T e) - M.latticeOrd T b.1 b.2 (M.entryCoroot T e) = 2
  by_cases hl : C.IsLongEntry e
  · have hl' : C.indexConj a = b := hl
    simp only [entryCoroot, hl, ↓reduceIte]
    rw [M.latticeOrd_basisVector_eq_indicator T a a, M.latticeOrd_basisVector_eq_indicator T a b, hl']
    norm_num [hab, Ne.symm hab]
  · have hl' : C.indexConj a ≠ b := hl
    have ha : a ≠ C.indexConj a := Ne.symm (not_or.mp hm).1
    have hb : b ≠ C.indexConj b := Ne.symm (not_or.mp hm).2
    have hlong : a ≠ C.indexConj b := fun h => hl' ((C.indexConj_eq_iff _ _).mpr h)
    simp only [entryCoroot, hl, ↓reduceIte, map_sub]
    rw [M.latticeOrd_basisVector_eq_indicator T a a, M.latticeOrd_basisVector_eq_indicator T b a,
      M.latticeOrd_basisVector_eq_indicator T a b, M.latticeOrd_basisVector_eq_indicator T b b]
    norm_num [ha, hb, hab, Ne.symm hab, Ne.symm hl', hlong]

/-- The Weyl class with the entry reflection permutations acts by the root and coroot. -/
theorem latticeAction_entryReflectionFamily {e : C.MatrixEntry} (he : e.2.1 ≠ e.2.2)
    (hm : ¬ C.IsMiddleEntry e) {x : B.W} (hx : M.model.weylPerm x = C.entryReflectionFamily e)
    (τ : T.Lattice) :
    (M.latticeAction T x (Multiplicative.ofAdd τ)).toAdd =
      τ - M.entryWeightHom T e τ • M.entryCoroot T e := by
  apply M.latticeOrd_injective T
  intro w i
  let y := (w, i)
  let z := C.entryReflectionPerm e y
  have ho := M.latticeOrd_entryReflectionPerm T e he hm τ y
  have hinv : C.entryReflectionPerm e z = y := by
    classical
    unfold z
    by_cases hl : C.IsLongEntry e
    · simp [entryReflectionPerm, hl, Equiv.swap_apply_self]
    · have hcomm := (Equiv.Perm.disjoint_swap_swap (C.disjoint_entry_swaps e he hm hl)).commute
      simp only [entryReflectionPerm, hl, ↓reduceIte]
      rw [← Equiv.Perm.mul_apply, ← pow_two, hcomm.mul_pow, pow_two, pow_two,
        Equiv.swap_mul_self, Equiv.swap_mul_self, mul_one]
      rfl
  have hact := M.latticeOrd_latticeAction T x τ z.1 z.2
  rw [hx] at hact
  change M.latticeOrd T (z.1, C.entryReflectionFamily e z.1 z.2).1
    (z.1, C.entryReflectionFamily e z.1 z.2).2 _ = _ at hact
  rw [C.entryReflectionFamily_pair, hinv] at hact
  rw [map_sub, map_zsmul]
  exact hact.trans ho

end MatrixChart

end Langlands.BaseChange.Unitary.SimilitudeModel

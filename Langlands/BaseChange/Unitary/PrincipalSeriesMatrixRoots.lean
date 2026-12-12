import Langlands.BaseChange.Unitary.PrincipalSeriesEntryReflections
import Langlands.BaseChange.Unitary.PrincipalSeriesEntryDegrees

/-! # Matrix root data for the group and its standard Levi subgroups

See `PrincipalSeriesMatrixRoots.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open PrincipalSeries

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n}

namespace MatrixChart

variable {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
  (M : C.MatrixChart B) (T : TorusCoordinates B) (P : Option (StandardLeviShape C.unitary))

open Classical in
/-- The finite set of positive nonmultipliable roots in the chosen coordinates. -/
def entryRootSet : Finset (T.Lattice →+ ℤ) := by
  letI : Fintype C.unitary.W := Fintype.ofFinite _
  exact (Finset.univ.filter (C.IsRootEntry P)).image (M.entryWeightHom T)

theorem mem_entryRootSet (r : T.Lattice →+ ℤ) :
    r ∈ M.entryRootSet T P ↔ ∃ e, C.IsRootEntry P e ∧ M.entryWeightHom T e = r := by
  classical
  simp only [entryRootSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Enumerate one representative entry for each positive nonmultipliable weight. -/
theorem exists_root_entries :
    ∃ (m : ℕ) (E : Fin m → C.MatrixEntry), (∀ i, C.IsRootEntry P (E i)) ∧
      Function.Injective (fun i => M.entryWeightHom T (E i)) ∧
      ∀ e, C.IsRootEntry P e → ∃ i, M.entryWeightHom T (E i) = M.entryWeightHom T e := by
  classical
  let s := M.entryRootSet T P
  let r := s.equivFin.symm
  have h (i : Fin s.card) : ∃ e, C.IsRootEntry P e ∧ M.entryWeightHom T e = (r i).val := by
    exact (M.mem_entryRootSet T P _).mp (r i).property
  choose E hE hr using h
  refine ⟨s.card, E, hE, ?_, ?_⟩
  · intro i j hij
    exact r.injective (Subtype.ext ((hr i).symm.trans (hij.trans (hr j))))
  · intro e he
    have hs : M.entryWeightHom T e ∈ s :=
      (M.mem_entryRootSet T P _).mpr ⟨e, he, rfl⟩
    refine ⟨r.symm ⟨_, hs⟩, ?_⟩
    rw [hr, r.apply_symm_apply]

/-- A Weyl permutation preserving the blocks takes an allowed nonmiddle entry weight
back to another such weight up to sign. -/
theorem exists_root_entry_action (x : B.W)
    (hx : ∀ Q ∈ P, ∀ w i, (Q.blocks w).coordinateBlock (M.model.weylPerm x w i) =
      (Q.blocks w).coordinateBlock i) {e : C.MatrixEntry} (he : C.IsRootEntry P e) :
    ∃ f, C.IsRootEntry P f ∧
      ((∀ τ, M.entryWeightHom T e (M.latticeAction T x (Multiplicative.ofAdd τ)).toAdd =
          M.entryWeightHom T f τ) ∨
        (∀ τ, M.entryWeightHom T e (M.latticeAction T x (Multiplicative.ofAdd τ)).toAdd =
          -M.entryWeightHom T f τ)) := by
  rcases e with ⟨w, a, b⟩
  let σ := M.model.weylPerm x w
  let i := σ.symm a
  let j := σ.symm b
  have hi : M.model.weylPerm x w i = a := σ.apply_symm_apply a
  have hj : M.model.weylPerm x w j = b := σ.apply_symm_apply b
  have hne : i ≠ j := fun h => he.1.1.ne (hi.symm.trans ((congrArg σ h).trans hj))
  have hblock (Q) (hQ : Q ∈ P) : (Q.blocks w).coordinateBlock i = (Q.blocks w).coordinateBlock j := by
    rw [← hx Q hQ w i, ← hx Q hQ w j, hi, hj]
    exact he.1.2 Q hQ
  have hfixed (k : Fin n) (hk : C.indexConj (w, k) = (w, k)) :
      C.indexConj (w, M.model.weylPerm x w k) = (w, M.model.weylPerm x w k) := by
    rw [← M.weylIndexPerm_apply x (w, k), ← M.weylIndexPerm_indexConj, hk]
  have hmi : C.indexConj (w, i) ≠ (w, i) := by
    intro h
    have h' := hfixed i h
    rw [hi] at h'
    exact he.2 (Or.inl h')
  have hmj : C.indexConj (w, j) ≠ (w, j) := by
    intro h
    have h' := hfixed j h
    rw [hj] at h'
    exact he.2 (Or.inr h')
  have heq (τ : T.Lattice) :
      M.entryWeightHom T (w, a, b) (M.latticeAction T x (Multiplicative.ofAdd τ)).toAdd =
        M.entryWeightHom T (w, i, j) τ := by
    have h₁ := M.latticeOrd_latticeAction T x τ w i
    have h₂ := M.latticeOrd_latticeAction T x τ w j
    rw [hi] at h₁
    rw [hj] at h₂
    exact congrArg₂ (· - ·) h₁ h₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨(w, i, j), ⟨⟨h, hblock⟩, not_or.mpr ⟨hmi, hmj⟩⟩, Or.inl heq⟩
  · refine ⟨C.reverseEntry (w, i, j), ⟨⟨h, fun Q hQ => (hblock Q hQ).symm⟩,
      not_or.mpr ⟨hmj, hmi⟩⟩, Or.inr fun τ => ?_⟩
    rw [heq, M.entryWeightHom_reverseEntry, AddMonoidHom.neg_apply, neg_neg]

/-- The matrix data for a root enumeration satisfy the positive-entry requirements. -/
theorem hasMatrixRootData_of_entries (D : C.EntryDegrees T.q) (R : RootData T)
    (E : Fin R.count → C.MatrixEntry) (hE : ∀ i, C.IsRootEntry P (E i))
    (hr : ∀ i, R.root i = M.entryWeightHom T (E i))
    (hk : ∀ i, R.kind i = entryKind D M T P (E i))
    (hcover : ∀ e, C.IsRootEntry P e → ∃ i, M.entryWeightHom T (E i) = M.entryWeightHom T e) :
    C.HasMatrixRootData T R M.incl P := by
  classical
  refine ⟨D.degree, D.card_eq, ?_, ?_, ?_⟩
  · intro f hf
    have hp := (Finset.mem_filter.mp hf).2
    by_cases hm : C.IsMiddleEntry f
    · obtain ⟨e, he, h⟩ := M.exists_double_of_middle T P hp hm
      obtain ⟨i, hi⟩ := hcover e he
      have hd (τ : T.Lattice) : M.entryWeightHom T (E i) τ = 2 * M.entryWeightHom T f τ := by
        rw [hi, h]
      have hl := (M.long_middle_of_double T (hE i).1.1.ne hp.1.ne hd).1
      have hh : M.HasHalfEntry T P (E i) := ⟨f, hp, hd⟩
      refine ⟨i, Or.inr ⟨D.degree (E i).1 / 2, ?_, ?_⟩⟩
      · simp only [hk, entryKind, hl, hh, ↓reduceIte]
      · rw [hr]
        exact hd
    · obtain ⟨i, hi⟩ := hcover f ⟨hp, hm⟩
      exact ⟨i, Or.inl (congrArg DFunLike.coe ((hr i).trans hi))⟩
  · intro i e he h
    rw [hr] at h
    exact (hE i).2 (M.long_middle_of_double T (Finset.mem_filter.mp he).2.1.ne
      (hE i).1.1.ne h).2.1
  · intro i
    rw [hr, hk]
    exact ⟨degreeSum_root D M T P (hE i).1, degreeSum_half D M T P (hE i).1⟩

/-- Construct root data on a matrix chart where all Weyl permutations preserve the blocks
and every reflection in an allowed nonmiddle entry has a Weyl representative. -/
theorem exists_matrixRootData (D : C.EntryDegrees T.q)
    (hb : ∀ x : B.W, ∀ Q ∈ P, ∀ w i, (Q.blocks w).coordinateBlock (M.model.weylPerm x w i) =
      (Q.blocks w).coordinateBlock i)
    (hs : ∀ e, C.IsRootEntry P e → ∃ x : B.W, M.model.weylPerm x = C.entryReflectionFamily e) :
    ∃ R : RootData T, C.HasMatrixRootData T R M.incl P := by
  classical
  obtain ⟨m, E, hE, hinj, hcover⟩ := M.exists_root_entries T P
  choose s hs' using fun i => hs (E i) (hE i)
  let r := fun i => M.entryWeightHom T (E i)
  let R : RootData T := {
    count := m
    root := r
    root_injective := hinj
    coroot := fun i => M.entryCoroot T (E i)
    reflection := s
    coroot_pairing := fun i => M.entryWeightHom_entryCoroot T (E i) (hE i).1.1.ne (hE i).2
    kind := fun i => entryKind D M T P (E i)
    positive_degree := fun i => entryKind_pos D M T P (E i)
    simple := Finset.univ.filter fun i => ¬ ∃ j k, r i = r j + r k
    simple_iff := fun i => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))
    action := M.latticeAction T
    valuation_equivariant := fun x t => (M.latticeAction_valuation T x t).symm
    reflection_action := fun i => M.latticeAction_entryReflectionFamily T (hE i).1.1.ne
      (hE i).2 (hs' i)
    root_action := by
      intro x i
      obtain ⟨f, hf, h⟩ := M.exists_root_entry_action T P x (hb x) (hE i)
      obtain ⟨j, hj⟩ := hcover f hf
      refine ⟨j, ?_⟩
      simpa only [r, hj] using h }
  exact ⟨R, M.hasMatrixRootData_of_entries T P D R E hE (fun _ => rfl) (fun _ => rfl) hcover⟩

end MatrixChart

variable (C) {q : ℕ}

/-- Existence of matrix root data for the full group, with the prescribed residue cardinality. -/
theorem exists_full_matrixRootData (h2 : IsUnit (2 : S)) (hq : 1 < q) (D : C.EntryDegrees q) :
    ∃ (T : TorusCoordinates C.principalSeriesBorel) (R : RootData T), T.q = q ∧
      C.HasMatrixRootData T R (MonoidHom.id C.T) none := by
  let M := C.fullMatrixChart h2
  let T := M.torusCoordinates q hq
  suffices ∃ R : RootData T, C.HasMatrixRootData T R M.incl none by
    obtain ⟨R, hR⟩ := this
    exact ⟨T, R, rfl, hR⟩
  apply M.exists_matrixRootData T none D
  · intro x Q hQ
    cases hQ
  · intro e he
    have hσ := C.isMirrorFamily_entryReflectionFamily e he.1.1.ne he.2
    exact ⟨_, C.weylPerm_permRepresentative h2 hσ⟩

/-- Existence of matrix root data for every standard Levi, using its own Weyl group. -/
theorem exists_levi_matrixRootData (h2 : IsUnit (2 : S)) (hq : 1 < q) (D : C.EntryDegrees q)
    (P : StandardLeviShape C.unitary) :
    ∃ (T : TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)) (R : RootData T), T.q = q ∧
      C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P) := by
  let M := C.leviMatrixChart h2 P
  let T := M.torusCoordinates q hq
  suffices ∃ R : RootData T, C.HasMatrixRootData T R M.incl (some P) by
    obtain ⟨R, hR⟩ := this
    exact ⟨T, R, rfl, hR⟩
  apply M.exists_matrixRootData T (some P) D
  · intro x Q hQ
    have h : P = Q := Option.some.inj hQ
    subst Q
    exact C.standardLevi_weylPerm_preserves_blocks h2 P x
  · intro e he
    have hσ := C.isMirrorFamily_entryReflectionFamily e he.1.1.ne he.2
    exact ⟨_, C.weylPerm_leviPermRepresentative h2 P hσ
      (C.entryReflectionFamily_preserves_blocks he.1 P rfl)⟩

end Langlands.BaseChange.Unitary.SimilitudeModel

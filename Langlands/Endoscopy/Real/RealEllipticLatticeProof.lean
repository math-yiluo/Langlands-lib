import Langlands.Endoscopy.Real.RealEllipticLatticeStatement
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # The reduced integral datum of the two orthogonal sign blocks -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EllipticDiscriminant EllipticConnected EllipticCohomology

namespace EllipticLattice

variable {m : ℕ} {r : PairSigns m}

/-! ## Coordinates and injectivity -/

private def firstIndex : Orbits m → Fin m
  | .inl (.inl p) | .inl (.inr p) => p.val.1
  | .inr i => i

private def lastIndex : Orbits m → Fin m
  | .inl (.inl p) | .inl (.inr p) => p.val.2
  | .inr i => i

private theorem endpoints {d : ℤ} (hd : 0 < d) (o : Orbits m) :
    lowerVector d o (firstIndex o) < 0 ∧ lowerVector d o (lastIndex o) ≠ 0 ∧
    ∀ i, lowerVector d o i ≠ 0 → firstIndex o ≤ i ∧ i ≤ lastIndex o := by
  rcases o with (⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | i <;>
    simp [lowerVector, firstIndex, lastIndex, axis, Pi.single_apply] <;> grind

private theorem lower_injective {d : ℤ} (hd : 0 < d) :
    Function.Injective (lowerVector (m := m) d) := by
  intro a b h
  obtain ⟨ha, ha', hA⟩ := endpoints hd a
  obtain ⟨hb, hb', hB⟩ := endpoints hd b
  rw [h] at ha ha' hA
  have h₁ := le_antisymm (hA _ hb.ne).1 (hB _ ha.ne).1
  have h₂ := le_antisymm (hB _ ha').2 (hA _ hb').2
  have h₃ := congrFun h (lastIndex a)
  clear h ha ha' hA hb hb' hB
  rcases a with (⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩) | i <;>
    rcases b with (⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩) | k <;>
    simp [firstIndex, lastIndex, lowerVector, axis, Pi.single_apply] at * <;> grind

private theorem lower_ne_neg {d : ℤ} (hd : 0 < d) (a b : Orbits m) :
    lowerVector d a ≠ -lowerVector d b := by
  intro h
  obtain ⟨ha, -, hA⟩ := endpoints hd a
  obtain ⟨hb, -, hB⟩ := endpoints hd b
  rw [h] at ha hA
  have hf := le_antisymm (hA _ (neg_ne_zero.mpr hb.ne)).1 (hB _ (neg_ne_zero.mp ha.ne)).1
  rw [hf, Pi.neg_apply] at ha
  omega

private theorem vector_injective {d : ℤ} (hd : 0 < d) :
    Function.Injective (vector (r := r) d) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Subtype.ext (lower_injective hd h))
  · exact (lower_ne_neg hd a.val b.val h).elim
  · exact (lower_ne_neg hd b.val a.val h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (lower_injective hd (neg_injective h)))

private theorem diagonal_two (i : Signed r) : vector 1 i ⬝ᵥ vector 2 i = 2 := by
  rcases i with ⟨(⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | a, _⟩ | ⟨(⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | a, _⟩ <;>
    simp [vector, lowerVector, axis, Pi.single_apply] <;> grind

/-! ## The two reflections have the same coordinate action -/

private def reflect (i : Signed r) : Lattice m ≃ₗ[ℤ] Lattice m :=
  Module.reflection (x := vector 1 i)
    (f := (dotProductEquiv ℤ (Fin m)).toLinearMap.flip (vector 2 i)) (diagonal_two i)

private theorem reflect_apply (i : Signed r) (x : Lattice m) :
    reflect i x = x - (x ⬝ᵥ vector 2 i) • vector 1 i := rfl

private theorem coreflect_apply (i : Signed r) (x : Lattice m) :
    reflect i x = x - (vector 1 i ⬝ᵥ x) • vector 2 i := by
  have h : ∃ k : ℤ, vector 2 i = k • vector 1 i := by
    rcases i with ⟨(_ | _) | _, _⟩ | ⟨(_ | _) | _, _⟩
    all_goals first | exact ⟨1, (one_smul ℤ _).symm⟩ | exact ⟨2, by simp [vector, lowerVector]⟩
  obtain ⟨k, hk⟩ := h
  rw [reflect_apply, hk, dotProduct_smul, dotProduct_comm x, smul_eq_mul, smul_smul, mul_comm]

/-- A signed permutation whose underlying permutation preserves the two blocks. -/
private def SignedAction (r : PairSigns m) (f : Lattice m ≃ₗ[ℤ] Lattice m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), (∀ a, r (some (σ a)) = r (some a)) ∧
    ∀ a, f (axis a) = axis (σ a) ∨ f (axis a) = -axis (σ a)

private theorem swap_sign {a b : Fin m} (h : r (some a) = r (some b)) (c : Fin m) :
    r (some (Equiv.swap a b c)) = r (some c) := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> grind

private theorem axis_dot (i j : Fin m) : axis i ⬝ᵥ axis j = if j = i then 1 else 0 := by
  simp [axis, Pi.single_apply, eq_comm]

private theorem reflect_lower (o : Roots r) : SignedAction r (reflect (.inl o)) := by
  rcases o with ⟨(⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | a, h⟩
  · change a < b at hab
    refine ⟨Equiv.swap a b, swap_sign (a := a) (b := b) h, fun c => Or.inl ?_⟩
    simp only [reflect_apply, vector, lowerVector, dotProduct_sub, axis_dot, Equiv.swap_apply_def]
    by_cases ha : c = a
    · subst c; simp [hab.ne']
    by_cases hb : c = b
    · subst c; simp [hab.ne, hab.ne']
    simp [ha, hb, Ne.symm ha, Ne.symm hb]
  · change a < b at hab
    refine ⟨Equiv.swap a b, swap_sign (a := a) (b := b) h.symm, fun c => ?_⟩
    simp only [reflect_apply, vector, lowerVector, dotProduct_neg, dotProduct_add, axis_dot,
      Equiv.swap_apply_def]
    by_cases ha : c = a
    · subst c; right; simp [hab.ne']
    by_cases hb : c = b
    · subst c; right; simp [hab.ne, hab.ne']
    left; simp [ha, hb, Ne.symm ha, Ne.symm hb]
  · refine ⟨1, fun _ => rfl, fun c => ?_⟩
    simp only [reflect_apply, vector, lowerVector, dotProduct_neg, dotProduct_smul, axis_dot,
      Equiv.Perm.one_apply]
    by_cases hc : a = c
    · subst c; right; simp [two_smul]
    left; simp [hc]

private theorem reflect_signed (i : Signed r) : SignedAction r (reflect i) := by
  rcases i with o | o
  · exact reflect_lower o
  · have he : reflect (Sum.inr o) = reflect (Sum.inl o) := by
      ext x : 1
      simp [reflect_apply, vector]
    rw [he]
    exact reflect_lower o

/-- A common index for the vector at every axial multiplier. -/
private def Indexed (r : PairSigns m) (v : ℤ → Lattice m) : Prop :=
  ∃ j : Signed r, ∀ d, vector d j = v d

private theorem Indexed.neg {v : ℤ → Lattice m} (h : Indexed r v) :
    Indexed r (fun d => -v d) := by
  obtain ⟨o | o, ho⟩ := h
  · exact ⟨.inr o, fun d => congrArg Neg.neg (ho d)⟩
  · exact ⟨.inl o, fun d => by simp only [← ho d, vector, neg_neg]⟩

private theorem indexed_sub {a b : Fin m} (h : r (some a) = r (some b)) (hne : a ≠ b) :
    Indexed r (fun _ => axis a - axis b) := by
  rcases hne.lt_or_gt with hab | hab
  · exact ⟨.inr ⟨.inl (.inl ⟨(a, b), hab⟩), h⟩, fun d => neg_sub _ _⟩
  · exact ⟨.inl ⟨.inl (.inl ⟨(b, a), hab⟩), h.symm⟩, fun d => rfl⟩

private theorem indexed_add {a b : Fin m} (h : r (some a) = r (some b)) (hne : a ≠ b) :
    Indexed r (fun _ => axis a + axis b) := by
  rcases hne.lt_or_gt with hab | hab
  · exact ⟨.inr ⟨.inl (.inr ⟨(a, b), hab⟩), h.symm⟩, fun d => neg_neg _⟩
  · exact ⟨.inr ⟨.inl (.inr ⟨(b, a), hab⟩), h⟩, fun d => (neg_neg _).trans (add_comm _ _)⟩

private theorem indexed_pair {f : Lattice m ≃ₗ[ℤ] Lattice m} (hf : SignedAction r f)
    {a b : Fin m} (h : r (some a) = r (some b)) (hne : a ≠ b) :
    Indexed r (fun _ => f (axis a - axis b)) ∧ Indexed r (fun _ => f (axis a + axis b)) := by
  obtain ⟨σ, hs, hv⟩ := hf
  have hh := (hs a).trans (h.trans (hs b).symm)
  have hsub := indexed_sub hh (σ.injective.ne hne)
  have hadd := indexed_add hh (σ.injective.ne hne)
  rw [map_add, map_sub]
  rcases hv a with ha | ha <;> rcases hv b with hb | hb <;> rw [ha, hb]
  · exact ⟨hsub, hadd⟩
  · rw [sub_neg_eq_add, ← sub_eq_add_neg]; exact ⟨hadd, hsub⟩
  · simpa only [sub_eq_add_neg, neg_add, neg_neg] using And.intro hadd.neg hsub.neg
  · rw [neg_sub_neg, ← neg_sub, ← neg_add]; exact ⟨hsub.neg, hadd.neg⟩

private theorem indexed_lower {f : Lattice m ≃ₗ[ℤ] Lattice m} (hf : SignedAction r f)
    (o : Roots r) : Indexed r (fun d => f (lowerVector d o.val)) := by
  rcases o with ⟨(⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | a, h⟩
  · exact (indexed_pair hf (a := b) (b := a) h.symm (Ne.symm (ne_of_lt hab))).1
  · simp only [lowerVector, map_neg]
    exact (indexed_pair hf (a := a) (b := b) h.symm (ne_of_lt hab)).2.neg
  · obtain ⟨σ, -, hv⟩ := hf
    rcases hv a with ha | ha
    · exact ⟨.inl ⟨.inr (σ a), rfl⟩, fun d => by
        simp only [vector, lowerVector, map_neg, map_smul, ha]⟩
    · exact ⟨short r (σ a), fun d => by
        simp only [short, vector, lowerVector, map_neg, map_smul, ha, smul_neg]⟩

private theorem indexed_reflect (i j : Signed r) : Indexed r (fun d => reflect i (vector d j)) := by
  rcases j with o | o
  · exact indexed_lower (reflect_signed i) o
  · simp only [vector, map_neg]
    exact (indexed_lower (reflect_signed i) o).neg

private def perm (i : Signed r) : Equiv.Perm (Signed r) :=
  Function.Involutive.toPerm (fun j => (indexed_reflect i j).choose) (by
    intro j
    apply vector_injective (d := 1) (by decide)
    refine ((indexed_reflect i _).choose_spec 1).trans ?_
    exact (congrArg (reflect i) ((indexed_reflect i j).choose_spec 1)).trans
      ((reflect i).symm_apply_apply _))

private def datum (r : PairSigns m) : Datum r where
  toLinearMap := (dotProductEquiv ℤ (Fin m)).toLinearMap
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ (dotProductEquiv ℤ (Fin m)).bijective
  root := ⟨vector 1, vector_injective (by decide)⟩
  coroot := ⟨vector 2, vector_injective (by decide)⟩
  root_coroot_two := diagonal_two
  reflectionPerm := perm
  reflectionPerm_root i j := ((indexed_reflect i j).choose_spec 1).symm
  reflectionPerm_coroot i j :=
    (coreflect_apply i (vector 2 j)).symm.trans ((indexed_reflect i j).choose_spec 2).symm

/-! ## Reducedness -/

private theorem primitive (i : Signed r) :
    (∃ a, vector 1 i a = 1 ∨ vector 1 i a = -1) ∧
    ∀ b, -1 ≤ vector 1 i b ∧ vector 1 i b ≤ 1 := by
  rcases i with ⟨(⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | a, _⟩ | ⟨(⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | a, _⟩ <;>
    refine ⟨⟨a, ?_⟩, fun j => ?_⟩ <;> simp [vector, lowerVector, axis, Pi.single_apply] <;> grind

private theorem reduced (r : PairSigns m) : (datum r).IsReduced := by
  constructor
  intro i j h
  have he := (datum r).pairing_smul_root_eq_of_not_linearIndependent h
  have hn : (datum r).pairing j i ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at he
    exact (smul_ne_zero (by decide : (2 : ℤ) ≠ 0) ((datum r).ne_zero j)) he.symm
  obtain ⟨a, ha⟩ := (primitive i).1
  have hb := (primitive j).2 a
  have hc := congrFun he a
  change (datum r).pairing j i * vector 1 i a = 2 * vector 1 j a at hc
  have hp : (datum r).pairing j i = 2 ∨ (datum r).pairing j i = -2 := by
    rcases ha with ha | ha <;> rw [ha] at hc <;> omega
  rcases hp with hp | hp
  · rw [hp] at he
    exact Or.inl (smul_right_injective (Lattice m) (by decide : (2 : ℤ) ≠ 0) he)
  · rw [hp, neg_smul, neg_eq_iff_eq_neg, ← smul_neg] at he
    exact Or.inr (smul_right_injective (Lattice m) (by decide : (2 : ℤ) ≠ 0) he)

/-! ## Successive differences in the order induced on each sign block -/

private def later (r : PairSigns m) (a : Fin m) : Finset (Fin m) :=
  Finset.univ.filter (fun b => a < b ∧ r (some a) = r (some b))

private theorem mem_later {a b : Fin m} : b ∈ later r a ↔ a < b ∧ r (some a) = r (some b) := by
  simp [later]

/-- Take the difference with the next coordinate in the block, or the terminal short root. -/
private def simpleIndex (r : PairSigns m) (a : Fin m) : Signed r :=
  if h : (later r a).Nonempty then
    let b := (later r a).min' h
    have hb : a < b ∧ r (some a) = r (some b) := mem_later.mp (Finset.min'_mem _ h)
    .inr ⟨.inl (.inl ⟨(a, b), hb.1⟩), hb.2⟩
  else short r a

private def support (r : PairSigns m) : Finset (Signed r) := Finset.univ.image (simpleIndex r)

private def cone (r : PairSigns m) (d : ℤ) : AddSubmonoid (Lattice m) :=
  AddSubmonoid.closure (vector d '' (support r : Set (Signed r)))

private theorem simple_mem (r : PairSigns m) (d : ℤ) (a : Fin m) :
    vector d (simpleIndex r a) ∈ cone r d :=
  AddSubmonoid.subset_closure ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ a), rfl⟩

private theorem chain (r : PairSigns m) (d : ℤ) (hd : d = 1 ∨ d = 2) (a : Fin m) :
    d • axis a ∈ cone r d ∧ ∀ b ∈ later r a, axis a - axis b ∈ cone r d := by
  induction a using WellFoundedGT.induction with
  | ind a ih =>
    have ha := simple_mem r d a
    rw [simpleIndex] at ha
    split at ha
    next h =>
      let b := (later r a).min' h
      obtain ⟨hab, hs⟩ : a < b ∧ r (some a) = r (some b) := mem_later.mp (Finset.min'_mem _ h)
      change -(axis b - axis a) ∈ cone r d at ha
      rw [neg_sub] at ha
      obtain ⟨hb, hdiff⟩ := ih b hab
      constructor
      · have hm : d • (axis a - axis b) ∈ cone r d := by
          rcases hd with rfl | rfl
          · rwa [one_smul]
          · rw [two_smul]; exact (cone r 2).add_mem ha ha
        have he := (cone r d).add_mem hm hb
        rwa [smul_sub, sub_add_cancel] at he
      · intro c hc
        rcases (show b ≤ c from Finset.min'_le _ _ hc).eq_or_lt with hbc | hbc
        · rwa [← hbc]
        have hbc' : c ∈ later r b := mem_later.mpr ⟨hbc, hs.symm.trans (mem_later.mp hc).2⟩
        have he := (cone r d).add_mem ha (hdiff c hbc')
        rwa [sub_add_sub_cancel] at he
    next h =>
      change - -(d • axis a) ∈ cone r d at ha
      rw [neg_neg] at ha
      exact ⟨ha, fun b hb => (h ⟨b, hb⟩).elim⟩

private theorem axis_mem (r : PairSigns m) (a : Fin m) : axis a ∈ cone r 1 := by
  simpa only [one_smul] using (chain r 1 (Or.inl rfl) a).1

private theorem upper_mem (d : ℤ) (hd : d = 1 ∨ d = 2) (o : Roots r) :
    vector d (Sum.inr o) ∈ cone r d := by
  rcases o with ⟨(⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) | a, h⟩
  · change -(axis b - axis a) ∈ cone r d
    rw [neg_sub]
    exact (chain r d hd a).2 b (mem_later.mpr ⟨hab, h⟩)
  · change - -(axis a + axis b) ∈ cone r d
    rw [neg_neg]
    rcases hd with rfl | rfl
    · exact (cone r 1).add_mem (axis_mem r a) (axis_mem r b)
    · have ha := (chain r 2 (Or.inr rfl) a).2 b (mem_later.mpr ⟨hab, h.symm⟩)
      have hb := (chain r 2 (Or.inr rfl) b).1
      rw [two_smul] at hb
      have he := (cone r 2).add_mem ha hb
      rwa [← add_assoc, sub_add_cancel] at he
  · change - -(d • axis a) ∈ cone r d
    rw [neg_neg]
    exact (chain r d hd a).1

private theorem in_cone_or_neg (d : ℤ) (hd : d = 1 ∨ d = 2) (i : Signed r) :
    vector d i ∈ cone r d ∨ -vector d i ∈ cone r d := by
  rcases i with o | o
  · exact Or.inr (upper_mem d hd o)
  · exact Or.inl (upper_mem d hd o)

/-- The simple roots span the coordinate lattice and there are at most `m` of them. -/
private theorem independent (r : PairSigns m) :
    LinearIndepOn ℤ (datum r).root (support r : Set (Signed r)) := by
  change LinearIndependent ℤ (fun j : support r => vector 1 j.val)
  apply linearIndependent_of_top_le_span_of_card_le_finrank
  · suffices ⊤ ≤ Submodule.span ℤ (vector 1 '' (support r : Set (Signed r))) by
      rw [Set.image_eq_range] at this
      exact this
    rw [← (Pi.basisFun ℤ (Fin m)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply]
    have h : cone r 1 ≤
        (Submodule.span ℤ (vector 1 '' (support r : Set (Signed r)))).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr (fun _ hx => Submodule.subset_span hx)
    exact h (axis_mem r a)
  · rw [Fintype.card_coe, Module.finrank_pi]
    exact Finset.card_image_le.trans_eq (Finset.card_univ : Finset.univ.card = Fintype.card (Fin m))

private def base (r : PairSigns m) : (datum r).Base where
  support := support r
  linearIndepOn_root := independent r
  linearIndepOn_coroot := (datum r).linearIndepOn_coroot_iff.mpr (independent r)
  root_mem_or_neg_mem := in_cone_or_neg 1 (Or.inl rfl)
  coroot_mem_or_neg_mem := in_cone_or_neg 2 (Or.inr rfl)

private theorem isPos_upper (o : Roots r) : (base r).IsPos (Sum.inr o) := by
  have hm : (datum r).root (Sum.inr o) ∈
      AddSubmonoid.closure ((datum r).root '' ((base r).support : Set (Signed r))) :=
    upper_mem 1 (Or.inl rfl) o
  rw [← Submodule.span_nat_eq_addSubmonoidClosure, Submodule.mem_toAddSubmonoid,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨c, hc⟩ := hm
  have he : (datum r).root (Sum.inr o) =
      ∑ j ∈ (base r).support, (c j : ℤ) • (datum r).root j := by
    simp only [natCast_zsmul, hc]
  rw [RootPairing.Base.isPos_iff', RootPairing.Base.height_eq_sum he]
  exact Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)

private theorem chamber (i : Signed r) : (base r).IsPos i ↔ i ∈ Set.range Sum.inr := by
  rcases i with o | o
  · have he : (datum r).reflectionPerm (.inr o) (.inr o) = Sum.inl o := by
      apply (datum r).root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      exact neg_neg _
    have hn : ¬ (base r).IsPos (.inl o) := by
      rw [← he]
      exact fun h => (RootPairing.Base.IsPos.neg_iff_not (base r) (.inr o)).mp h (isPos_upper o)
    simp [hn]
  · exact iff_of_true (isPos_upper o) (Set.mem_range_self o)

end EllipticLattice

open EllipticLattice

/-- The two sign blocks realize the reduced integral based root datum in the prescribed chamber. -/
theorem realEllipticLattice : RealEllipticLatticeStatement := by
  intro m r
  exact ⟨datum r, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, reduced r, base r, chamber⟩

end Langlands.Endoscopy.Real

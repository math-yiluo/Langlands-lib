import Langlands.BaseChange.Unitary.PrincipalSeriesUnitaryThree
import Langlands.BaseChange.Unitary.PrincipalSeriesHeisenbergStep

/-!
# The middle reflection of a fixed factor of odd size

The three middle coordinates at a fixed index form a unitary block. Extracting their
upper entries defines a retraction of the Borel radical onto the intertwining radical
of the middle reflection. The Heisenberg chart and the Iwasawa decomposition on this
block give the nonreduced rank-one spherical integral.
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.GeneralLinear

section GapTwo

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The entry at coordinates `(p, p + 2)` of a product of upper unipotent matrices. -/
theorem upperUnipotent_mul_entry_two {A B : GL (Fin n) R} (hA : A ∈ upperUnipotent n R)
    (hB : B ∈ upperUnipotent n R) {p m q : Fin n} (hm : m.val = p.val + 1)
    (hq : q.val = p.val + 2) :
    (A * B).val p q = A.val p q + A.val p m * B.val m q + B.val p q := by
  rw [mem_upperUnipotent_iff] at hA hB
  have hpm : p ≠ m := fun h => by rw [h] at hm; omega
  have hpq : p ≠ q := fun h => by rw [h] at hq; omega
  have hmq : m ≠ q := fun h => by rw [← h] at hq; omega
  rw [Units.val_mul, Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ ({p, m, q} : Finset (Fin n)))]
  · rw [Finset.sum_insert (by simp [hpm, hpq]), Finset.sum_insert (by simp [hmq]),
      Finset.sum_singleton, hA.2 p, hB.2 q]
    ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨hkp, hkm, hkq⟩ := hk
    rcases lt_or_gt_of_ne hkp with h | h
    · rw [hA.1 p k h, zero_mul]
    · have hqk : q < k := by
        rw [Fin.lt_def] at h ⊢
        have h1 : k.val ≠ m.val := fun e => hkm (Fin.ext e)
        have h2 : k.val ≠ q.val := fun e => hkq (Fin.ext e)
        omega
      rw [hB.1 k q hqk, mul_zero]

/-- The entry at coordinates `(p, p + 2)` of the inverse of an upper unipotent matrix. -/
theorem upperUnipotent_inv_entry_two {A : GL (Fin n) R} (hA : A ∈ upperUnipotent n R)
    {p m q : Fin n} (hm : m.val = p.val + 1) (hq : q.val = p.val + 2) :
    (A⁻¹).val p q = -A.val p q + A.val p m * A.val m q := by
  have h := upperUnipotent_mul_entry_two hA ((upperUnipotent n R).inv_mem hA) hm hq
  have hpq : p ≠ q := fun h => by rw [h] at hq; omega
  rw [mul_inv_cancel, Units.val_one, one_apply_ne hpq,
    upperUnipotent_inv_entry_adjacent hA (show q.val = m.val + 1 by omega)] at h
  linear_combination -h

/-- The transposition `(p, p + 2)` preserves the order of all pairs `i < j` other than
`(p, p + 1)`, `(p, p + 2)` and `(p + 1, p + 2)`. -/
theorem swap_lt_swap_of_gap {p m q : Fin n} (hm : m.val = p.val + 1) (hq : q.val = p.val + 2)
    {i j : Fin n} (hij : i < j) (h1 : ¬(i = p ∧ j = m)) (h2 : ¬(i = p ∧ j = q))
    (h3 : ¬(i = m ∧ j = q)) : Equiv.swap p q i < Equiv.swap p q j := by
  rw [Fin.lt_def] at hij ⊢
  simp only [Fin.ext_iff] at h1 h2 h3
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

end GapTwo

end Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary

noncomputable section

open GeneralLinear

namespace SimilitudeModel

open Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The middle coordinate `p + 1` of the triple `(p, p + 1, p̄)`, `p̄ = p + 2`. -/
def oddMid {p : Fin n} (hp : p.rev.val = p.val + 2) : Fin n :=
  ⟨p.val + 1, by have := p.rev.isLt; omega⟩

theorem oddMid_val {p : Fin n} (hp : p.rev.val = p.val + 2) : (oddMid hp).val = p.val + 1 := rfl

theorem oddMid_rev {p : Fin n} (hp : p.rev.val = p.val + 2) : (oddMid hp).rev = oddMid hp := by
  have h := Fin.val_rev p
  ext
  rw [Fin.val_rev, oddMid_val]
  omega

/-- The coordinates `(p, p + 1, p̄)` of the middle triple, `p̄ = p + 2`, as a function. -/
def oddTripleFun {p : Fin n} (hp : p.rev.val = p.val + 2) : Fin 3 → Fin n :=
  ![p, oddMid hp, p.rev]

theorem oddTripleFun_strictMono {p : Fin n} (hp : p.rev.val = p.val + 2) :
    StrictMono (oddTripleFun hp) := by
  have h := Fin.val_rev p
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change p < oddMid hp
    rw [Fin.lt_def, oddMid_val]
    omega
  · change oddMid hp < p.rev
    rw [Fin.lt_def, oddMid_val]
    omega

/-- The coordinates `(p, p + 1, p̄)` of the middle triple, `p̄ = p + 2`. -/
def oddTriple {p : Fin n} (hp : p.rev.val = p.val + 2) : Fin 3 ↪ Fin n :=
  ⟨oddTripleFun hp, (oddTripleFun_strictMono hp).injective⟩

theorem oddTriple_zero {p : Fin n} (hp : p.rev.val = p.val + 2) : oddTriple hp 0 = p := rfl

theorem oddTriple_one {p : Fin n} (hp : p.rev.val = p.val + 2) :
    oddTriple hp 1 = oddMid hp := rfl

theorem oddTriple_two {p : Fin n} (hp : p.rev.val = p.val + 2) : oddTriple hp 2 = p.rev := rfl

theorem oddTriple_rev {p : Fin n} (hp : p.rev.val = p.val + 2) (a : Fin 3) :
    oddTriple hp a.rev = (oddTriple hp a).rev := by
  fin_cases a
  · rfl
  · exact (oddMid_rev hp).symm
  · exact (Fin.rev_rev p).symm

theorem oddTriple_strictMono {p : Fin n} (hp : p.rev.val = p.val + 2) :
    StrictMono (oddTriple hp) :=
  oddTripleFun_strictMono hp

variable [LinearOrder C.unitary.W]

section Embedding

variable (w : C.unitary.FixedIndex) {p : Fin n} (hp : p.rev.val = p.val + 2)

/-- The homomorphism `Φ : unitaryThree c → G` whose `w`-component is the block at
`(p, p + 1, p̄)`. -/
def oddEmbedding : unitaryThree (C.unitary.fixedConj w w.property) →* C.G :=
  C.unitaryInclusion.comp (MonoidHom.codRestrict
    (MulEquiv.piUnits.symm.toMonoidHom.comp ((C.unitary.fixedPi w).comp
      ((blockEmbed (oddTriple hp)).comp (unitaryThree _).subtype)))
    C.unitary.G fun A => C.unitary.fixedPi_mem_G w
      ((C.fixedTwist_apply w _).trans
        ((revTwist_blockEmbed _ (oddTriple_rev hp) _).trans
          (congrArg (blockEmbed (oddTriple hp))
            (show revTwist _ (A : GL (Fin 3) (C.unitary.B w)) = A from A.property)))))

theorem toPi_oddEmbedding (A : unitaryThree (C.unitary.fixedConj w w.property))
    (v : C.unitary.W) :
    C.toPi (C.oddEmbedding w hp A) v =
      C.unitary.fixedPi w (blockEmbed (oddTriple hp) (A : GL (Fin 3) (C.unitary.B w))) v := by
  rw [oddEmbedding, MonoidHom.comp_apply, toPi_unitaryInclusion]
  simp [UnramifiedUnitaryDatum.matrixComponent]

theorem toPi_oddEmbedding_self (A : unitaryThree (C.unitary.fixedConj w w.property)) :
    C.toPi (C.oddEmbedding w hp A) w =
      blockEmbed (oddTriple hp) (A : GL (Fin 3) (C.unitary.B w)) := by
  rw [toPi_oddEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi]

theorem toPi_oddEmbedding_of_ne (A : unitaryThree (C.unitary.fixedConj w w.property))
    {v : C.unitary.W} (hv : v ≠ w) : C.toPi (C.oddEmbedding w hp A) v = 1 := by
  rw [toPi_oddEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi, Pi.mulSingle_eq_of_ne hv]

theorem twistPi_toPi_oddEmbedding (A : unitaryThree (C.unitary.fixedConj w w.property)) :
    C.twistPi (C.toPi (C.oddEmbedding w hp A)) = C.toPi (C.oddEmbedding w hp A) :=
  C.twistPi_toPi_of_multiplier_eq_one (C.multiplier_unitaryInclusion _)

/-- The entries of `Φ(A)` at the triple are the entries of `A`. -/
theorem oddEmbedding_entry (A : unitaryThree (C.unitary.fixedConj w w.property)) (a b : Fin 3) :
    (C.toPi (C.oddEmbedding w hp A) w).val (oddTriple hp a) (oddTriple hp b) =
      (A : GL (Fin 3) (C.unitary.B w)).val a b := by
  rw [toPi_oddEmbedding_self]
  exact blockEmbed_apply_range (oddTriple hp) _ a b

theorem oddEmbedding_mem_N {A : unitaryThree (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 3) (C.unitary.B w)) ∈ upperUnipotent 3 (C.unitary.B w)) :
    C.oddEmbedding w hp A ∈ C.N := by
  have hA' := (mem_upperUnipotent_iff _ _ _).mp hA
  refine C.mem_N_of_component (C.twistPi_toPi_oddEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_oddEmbedding_of_ne w hp A hv)
  rw [toPi_oddEmbedding_self]
  exact blockEmbed_mem_upperUnipotent (oddTriple_strictMono hp) hA'.1 hA'.2

theorem oddEmbedding_mem_oppositeRadical {A : unitaryThree (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 3) (C.unitary.B w)) ∈ lowerUnipotent 3 (C.unitary.B w)) :
    C.oddEmbedding w hp A ∈ C.oppositeRadical := by
  have hA' := (mem_lowerUnipotent_iff _ _ _).mp hA
  refine C.mem_oppositeRadical_of_component (C.twistPi_toPi_oddEmbedding w hp A) (w := w)
    ?_ (fun v hv _ => C.toPi_oddEmbedding_of_ne w hp A hv)
  rw [toPi_oddEmbedding_self]
  exact blockEmbed_mem_lowerUnipotent (oddTriple_strictMono hp) hA'.1 hA'.2

theorem oddEmbedding_mem_T {A : unitaryThree (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 3) (C.unitary.B w)).val.IsDiag) :
    C.oddEmbedding w hp A ∈ C.T := by
  refine C.mem_T_of_component (C.twistPi_toPi_oddEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_oddEmbedding_of_ne w hp A hv)
  rw [toPi_oddEmbedding_self]
  exact blockEmbed_isDiag (oddTriple hp) hA

theorem oddEmbedding_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n]
    {A : unitaryThree (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 3) (C.unitary.B w)) ∈ integralMatrices (C.unitary.B w) 3) :
    C.oddEmbedding w hp A ∈ C.K.subgroup := by
  refine C.mem_K_of_component (C.twistPi_toPi_oddEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_oddEmbedding_of_ne w hp A hv)
  rw [toPi_oddEmbedding_self]
  rw [mem_integralMatrices_iff] at hA
  exact blockEmbed_mem_integralMatrices _ hA.1 hA.2

/-- `Φ` is continuous. -/
theorem continuous_oddEmbedding [IsTopologicalRing S] [T2Space S] [NeZero n] :
    Continuous (C.oddEmbedding w hp) := by
  refine C.continuous_of_twistPi (C.twistPi_toPi_oddEmbedding w hp) fun v => Or.inl ?_
  by_cases h1 : v = w
  · subst h1
    exact ((continuous_blockEmbed _).comp continuous_subtype_val).congr fun A =>
      (C.toPi_oddEmbedding_self w hp A).symm
  · have hc : Continuous fun _ : unitaryThree (C.unitary.fixedConj w w.property) =>
        (1 : GeneralLinear n (C.unitary.B v)) := continuous_const
    exact hc.congr fun A => (C.toPi_oddEmbedding_of_ne w hp A h1).symm

end Embedding

section Rep

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (w : C.unitary.FixedIndex) {p : Fin n} (hp : p.rev.val = p.val + 2)

/-- The transposition of the two outer coordinates of the block is induced by its Weyl element. -/
theorem oddEmbedding_swap :
    C.oddEmbedding w hp (unitaryThreeSwap _) =
      C.permElement (C.isMirrorFamily_middlePerm w p) := by
  have hσ := C.isMirrorFamily_middlePerm w p
  apply C.toPi_injective
  funext v
  rw [C.toPi_permElement hσ]
  change _ = permutation n _ (C.middlePerm w p v)
  by_cases hv : v = w
  · subst hv
    rw [toPi_oddEmbedding_self, middlePerm_self, unitaryThreeSwap_coe, blockEmbed_swapThree,
      oddTriple_zero, oddTriple_two]
  · rw [C.toPi_oddEmbedding_of_ne w hp _ hv, middlePerm_of_ne _ w p hv, map_one]

theorem oddRep_inv_conj (A : unitaryThree (C.unitary.fixedConj w w.property)) :
    ((C.middleRep w p).element : C.G)⁻¹ * C.oddEmbedding w hp A *
      (C.middleRep w p).element =
        C.oddEmbedding w hp ((unitaryThreeSwap _)⁻¹ * A * unitaryThreeSwap _) := by
  rw [middleRep_element, map_mul, map_mul, map_inv, oddEmbedding_swap]

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The two adjacent entries of the middle block of an element of `N` are negative conjugates. -/
theorem oddMiddle_entry_second {u : C.G} (hu : u ∈ C.N) :
    (C.toPi u w).val (oddMid hp) p.rev =
      -C.unitary.fixedConj w w.property ((C.toPi u w).val p (oddMid hp)) := by
  rw [C.toPi_entry_of_twistPi_fixed (C.twistPi_toPi_of_mem_N hu) w (oddMid hp) p.rev,
    Fin.rev_rev, oddMid_rev,
    upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) (oddMid_val hp), map_neg]

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The corner entry of the middle block has trace equal to minus the norm of the
first adjacent entry. -/
theorem oddMiddle_entry_trace {u : C.G} (hu : u ∈ C.N) :
    (C.toPi u w).val p p.rev + C.unitary.fixedConj w w.property ((C.toPi u w).val p p.rev) =
      -((C.toPi u w).val p (oddMid hp) *
        C.unitary.fixedConj w w.property ((C.toPi u w).val p (oddMid hp))) := by
  have h := congrArg (C.unitary.fixedConj w w.property)
    (C.toPi_entry_of_twistPi_fixed (C.twistPi_toPi_of_mem_N hu) w p p.rev)
  rw [C.unitary.fixedConj_fixedConj, Fin.rev_rev,
    upperUnipotent_inv_entry_two (C.toPi_mem_upperUnipotent hu w) (oddMid_val hp) hp,
    C.oddMiddle_entry_second w hp hu] at h
  linear_combination h

/-- Conjugation by the middle reflection preserves upper unipotence precisely when the
first adjacent entry and the corner entry of the block vanish. -/
theorem oddMid_entries_eq_zero_iff {u : C.G} (hu : u ∈ C.N) :
    ((C.toPi u w).val p (oddMid hp) = 0 ∧ (C.toPi u w).val p p.rev = 0) ↔
      ((C.middleRep w p).element : C.G)⁻¹ * u * (C.middleRep w p).element ∈ C.N := by
  have hm := oddMid_val hp
  have hpm : p < oddMid hp := by rw [Fin.lt_def]; omega
  have hmq : oddMid hp < p.rev := by rw [Fin.lt_def]; omega
  have hpq := hpm.trans hmq
  have hσ := C.isMirrorFamily_middlePerm w p
  rw [middleRep_element]
  constructor
  · rintro ⟨ha, hb⟩
    have hd := C.oddMiddle_entry_second w hp hu
    rw [ha, map_zero, neg_zero] at hd
    have hg : C.twistPi (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ)) =
        C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) :=
      C.twistPi_toPi_mul (C.twistPi_toPi_mul
        (C.twistPi_toPi_inv (C.twistPi_toPi_permElement hσ)) (C.twistPi_toPi_of_mem_N hu))
        (C.twistPi_toPi_permElement hσ)
    refine C.mem_N_of_components hg (w := (w : C.unitary.W)) ?_ ?_
    · have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu w)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, middlePerm_self]
        by_cases h1 : j = p ∧ i = oddMid hp
        · obtain ⟨rfl, rfl⟩ := h1
          rw [Equiv.swap_apply_of_ne_of_ne hpm.ne' hmq.ne, Equiv.swap_apply_left]
          exact hd
        by_cases h2 : j = p ∧ i = p.rev
        · obtain ⟨rfl, rfl⟩ := h2
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact hb
        by_cases h3 : j = oddMid hp ∧ i = p.rev
        · obtain ⟨rfl, rfl⟩ := h3
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hpm.ne' hmq.ne]
          exact ha
        exact hU.1 _ _ (swap_lt_swap_of_gap hm hp hji h1 h2 h3)
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
    · intro v hv _
      have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu v)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, middlePerm_of_ne _ w p hv]
        exact hU.1 i j hji
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
  · intro hN
    have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hN w)
    have ha := hU.1 p.rev (oddMid hp) hmq
    have hb := hU.1 p.rev p hpq
    rw [C.toPi_permElement_conj_entry hσ, middlePerm_self, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hpm.ne' hmq.ne] at ha
    rw [C.toPi_permElement_conj_entry hσ, middlePerm_self, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at hb
    exact ⟨ha, hb⟩

section Param

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  (P : UnramifiedFixedFieldParameter (C.unitary.B w) (C.unitary.fixedConj w w.property) L)

/-- The Heisenberg coordinates of the middle block, extracted from its three upper entries. -/
def oddCoordinate (g : C.G) : C.unitary.B w × L :=
  let A := (C.toPi g w).val
  (A p (oddMid hp), P.coord (A p p.rev - A p (oddMid hp) * A (oddMid hp) p.rev * P.traceOne))

omit [LinearOrder C.unitary.W] in
theorem continuous_oddCoordinate : Continuous (C.oddCoordinate w hp P) :=
  (C.continuous_coordinate w p (oddMid hp)).prodMk
    (P.continuous_coord.comp ((C.continuous_coordinate w p p.rev).sub
      (((C.continuous_coordinate w p (oddMid hp)).mul
        (C.continuous_coordinate w (oddMid hp) p.rev)).mul continuous_const)))

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
/-- The unitary Heisenberg element reconstructed from the coordinates of an element of `N`
has the same three upper entries in the middle block. -/
theorem oddCoordinate_heisElement_coe {u : C.G} (hu : u ∈ C.N) :
    (P.heisElement (C.oddCoordinate w hp P u).1 (C.oddCoordinate w hp P u).2 :
        GL (Fin 3) (C.unitary.B w)) =
      upperThree ((C.toPi u w).val p (oddMid hp)) ((C.toPi u w).val p p.rev)
        ((C.toPi u w).val (oddMid hp) p.rev) := by
  let c := C.unitary.fixedConj w w.property
  let a := (C.toPi u w).val p (oddMid hp)
  let b := (C.toPi u w).val p p.rev
  have hd : (C.toPi u w).val (oddMid hp) p.rev = -c a :=
    C.oddMiddle_entry_second w hp hu
  have htr : b + c b = -(a * c a) := C.oddMiddle_entry_trace w hp hu
  have hskew : c (b + a * c a * P.traceOne) = -(b + a * c a * P.traceOne) := by
    rw [map_add, map_mul, map_mul, P.conj_conj]
    linear_combination htr + (a * c a) * P.traceOne_add_conj
  rw [P.heisElement_coe, oddCoordinate, hd]
  change upperThree a (P.heisCorner a (P.coord (b - a * (-c a) * P.traceOne))) (-c a) = _
  rw [mul_neg, neg_mul, sub_neg_eq_add, UnramifiedFixedFieldParameter.heisCorner, P.root_coord hskew]
  congr 1
  ring

/-- The Heisenberg element supported on the middle block, viewed in the similitude group. -/
def oddHeisenberg (a : C.unitary.B w) (t : L) : C.G :=
  C.oddEmbedding w hp (P.heisElement a t)

theorem oddHeisenberg_mem_intertwiningRadical (a : C.unitary.B w) (t : L) :
    C.oddHeisenberg w hp P a t ∈ C.principalSeriesBorel.intertwiningRadical (C.middleRep w p) := by
  rw [PrincipalSeries.BorelData.mem_intertwiningRadical_iff', oddHeisenberg]
  refine ⟨C.oddEmbedding_mem_N w hp ?_, ?_⟩
  · rw [P.heisElement_coe]
    exact upperThree_mem_upperUnipotent _ _ _
  · rw [oddRep_inv_conj]
    apply C.oddEmbedding_mem_oppositeRadical w hp
    change (swapThree⁻¹ * (P.heisElement a t : GL (Fin 3) (C.unitary.B w)) * swapThree) ∈ _
    rw [P.heisElement_coe]
    exact swapThree_conj_upperThree_mem_lowerUnipotent _ _ _

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem oddCoordinate_oddHeisenberg (a : C.unitary.B w) (t : L) :
    C.oddCoordinate w hp P (C.oddHeisenberg w hp P a t) = (a, t) := by
  have he (i j : Fin 3) := C.oddEmbedding_entry w hp (P.heisElement a t) i j
  have ha := he 0 1
  have hb := he 0 2
  have hd := he 1 2
  rw [oddTriple_zero, oddTriple_one] at ha
  rw [oddTriple_zero, oddTriple_two] at hb
  rw [oddTriple_one, oddTriple_two] at hd
  rw [P.heisElement_coe, upperThree_val] at ha hb hd
  change _ = a at ha
  change _ = P.heisCorner a t at hb
  change _ = -C.unitary.fixedConj w w.property a at hd
  rw [oddCoordinate, oddHeisenberg, ha, hb, hd, mul_neg, neg_mul, sub_neg_eq_add,
    P.coord_heisCorner_add]

/-- Retraction onto the Heisenberg group supported on the middle block. -/
def oddRetraction (u : C.G) : C.G :=
  C.oddHeisenberg w hp P (C.oddCoordinate w hp P u).1 (C.oddCoordinate w hp P u).2

theorem oddRetraction_mem_intertwiningRadical (u : C.G) :
    C.oddRetraction w hp P u ∈ C.principalSeriesBorel.intertwiningRadical (C.middleRep w p) :=
  C.oddHeisenberg_mem_intertwiningRadical w hp P _ _

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem oddRetraction_mul {u v : C.G} (hu : u ∈ C.N) (hv : v ∈ C.N) :
    C.oddRetraction w hp P (u * v) =
      C.oddRetraction w hp P u * C.oddRetraction w hp P v := by
  rw [oddRetraction, oddRetraction, oddRetraction, oddHeisenberg, oddHeisenberg, oddHeisenberg,
    ← map_mul]
  apply congrArg (C.oddEmbedding w hp)
  apply Subtype.ext
  rw [Subgroup.coe_mul, C.oddCoordinate_heisElement_coe w hp P hu,
    C.oddCoordinate_heisElement_coe w hp P hv, C.oddCoordinate_heisElement_coe w hp P
      (C.N.mul_mem hu hv), upperThree_mul]
  have hU := C.toPi_mem_upperUnipotent hu w
  have hV := C.toPi_mem_upperUnipotent hv w
  have hm := oddMid_val hp
  have hm' : p.rev.val = (oddMid hp).val + 1 := by omega
  rw [map_mul, Pi.mul_apply, upperUnipotent_mul_entry_adjacent hU hV hm,
    upperUnipotent_mul_entry_adjacent hU hV hm', upperUnipotent_mul_entry_two hU hV hm hp]
  congr 1
  ring

theorem oddRetraction_eq_one_iff {u : C.G} (hu : u ∈ C.N) :
    C.oddRetraction w hp P u = 1 ↔
      ((C.middleRep w p).element : C.G)⁻¹ * u * (C.middleRep w p).element ∈ C.N := by
  rw [← C.oddMid_entries_eq_zero_iff w hp hu]
  constructor
  · intro h
    have entry (i j : Fin 3) (hij : oddTriple hp i ≠ oddTriple hp j) :
        (upperThree ((C.toPi u w).val p (oddMid hp)) ((C.toPi u w).val p p.rev)
          ((C.toPi u w).val (oddMid hp) p.rev)).val i j = 0 := by
      have he := C.oddEmbedding_entry w hp
        (P.heisElement (C.oddCoordinate w hp P u).1 (C.oddCoordinate w hp P u).2) i j
      rw [← C.oddCoordinate_heisElement_coe w hp P hu, ← he]
      change (C.toPi (C.oddRetraction w hp P u) w).val _ _ = _
      rw [h, map_one, Pi.one_apply, Units.val_one, one_apply_ne hij]
    exact ⟨entry 0 1 ((oddTriple hp).injective.ne (by decide)),
      entry 0 2 ((oddTriple hp).injective.ne (by decide))⟩
  · rintro ⟨ha, hb⟩
    have hd := C.oddMiddle_entry_second w hp hu
    rw [ha, map_zero, neg_zero] at hd
    have h1 : P.heisElement (C.oddCoordinate w hp P u).1 (C.oddCoordinate w hp P u).2 = 1 := by
      apply Subtype.ext
      rw [C.oddCoordinate_heisElement_coe w hp P hu, ha, hb, hd, upperThree_zero]
      rfl
    rw [oddRetraction, oddHeisenberg, h1, map_one]

theorem oddRetraction_eq_self {x : C.G}
    (hx : x ∈ C.principalSeriesBorel.intertwiningRadical (C.middleRep w p)) :
    C.oddRetraction w hp P x = x := by
  let U := C.principalSeriesBorel.intertwiningRadical (C.middleRep w p)
  let ρ := C.oddRetraction w hp P
  let y := x * (ρ x)⁻¹
  have hr : ρ x ∈ U := C.oddRetraction_mem_intertwiningRadical w hp P x
  have hy : y ∈ U := U.mul_mem hx (U.inv_mem hr)
  have hρIdem : ρ (ρ x) = ρ x := by
    change ρ (C.oddHeisenberg w hp P _ _) = C.oddHeisenberg w hp P _ _
    simp only [ρ, oddRetraction, C.oddCoordinate_oddHeisenberg]
  have hρmul : ∀ u ∈ C.principalSeriesBorel.borel.U, ∀ v ∈ C.principalSeriesBorel.borel.U,
      ρ (u * v) = ρ u * ρ v := fun _ hu _ hv => C.oddRetraction_mul w hp P hu hv
  have h1 : ρ y = 1 := by
    change ρ (x * (ρ x)⁻¹) = 1
    rw [hρmul _ hx.1 _ (C.N.inv_mem hr.1),
      PrincipalSeries.BorelData.retraction_inv ρ hρmul hr.1, hρIdem, mul_inv_cancel]
  have hN := (C.oddRetraction_eq_one_iff w hp P hy.1).mp h1
  have hop := ((PrincipalSeries.BorelData.mem_intertwiningRadical_iff' (C.middleRep w p) y).mp
    hy).2
  have hz : ((C.middleRep w p).element : C.G)⁻¹ * y * (C.middleRep w p).element ∈
      C.N ⊓ C.oppositeRadical := ⟨hN, hop⟩
  rw [C.N_inf_oppositeRadical, Subgroup.mem_bot] at hz
  have hy1 : y = 1 := by
    simpa [← mul_assoc] using congrArg (fun z : C.G =>
      ((C.middleRep w p).element : C.G) * z * ((C.middleRep w p).element : C.G)⁻¹) hz
  exact (mul_inv_eq_one.mp hy1).symm

theorem continuous_oddHeisenberg :
    Continuous (fun x : C.unitary.B w × L => C.oddHeisenberg w hp P x.1 x.2) := by
  apply (C.continuous_oddEmbedding w hp).comp
  apply continuous_induced_rng.mpr
  rw [Units.continuous_iff]
  have ha : Continuous (Prod.fst : C.unitary.B w × L → C.unitary.B w) := continuous_fst
  have hc : Continuous (fun x : C.unitary.B w × L =>
      C.unitary.fixedConj w w.property x.1) :=
    (C.unitary.fixedConj_continuous w w.property).comp continuous_fst
  have hb : Continuous (fun x : C.unitary.B w × L => P.heisCorner x.1 x.2) :=
    (((ha.mul hc).neg).mul continuous_const).add (P.continuous_root.comp continuous_snd)
  constructor
  · refine continuous_matrix fun i j => ?_
    change Continuous fun x : C.unitary.B w × L =>
      (!![1, x.1, P.heisCorner x.1 x.2; 0, 1, -C.unitary.fixedConj w w.property x.1; 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) (C.unitary.B w)) i j
    fin_cases i <;> fin_cases j <;> first
      | exact continuous_const
      | exact ha
      | exact hb
      | exact hc.neg
  · refine continuous_matrix fun i j => ?_
    change Continuous fun x : C.unitary.B w × L =>
      (!![1, -x.1, x.1 * (-C.unitary.fixedConj w w.property x.1) - P.heisCorner x.1 x.2;
        0, 1, -(-C.unitary.fixedConj w w.property x.1); 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) (C.unitary.B w)) i j
    fin_cases i <;> fin_cases j <;> first
      | exact continuous_const
      | exact ha.neg
      | exact (ha.mul hc.neg).sub hb
      | exact hc.neg.neg

/-- The Heisenberg chart of the odd middle intertwining radical. -/
def oddParam :
    C.unitary.B w × L ≃ₜ C.principalSeriesBorel.intertwiningRadical (C.middleRep w p) where
  toFun x := ⟨C.oddHeisenberg w hp P x.1 x.2, C.oddHeisenberg_mem_intertwiningRadical w hp P _ _⟩
  invFun u := C.oddCoordinate w hp P u
  left_inv := fun ⟨a, t⟩ => C.oddCoordinate_oddHeisenberg w hp P a t
  right_inv := fun u => Subtype.ext (C.oddRetraction_eq_self w hp P u.property)
  continuous_toFun := (C.continuous_oddHeisenberg w hp P).subtype_mk _
  continuous_invFun := (C.continuous_oddCoordinate w hp P).comp continuous_subtype_val

theorem oddParam_apply (x : C.unitary.B w × L) :
    (C.oddParam w hp P x : C.G) = C.oddHeisenberg w hp P x.1 x.2 := rfl

theorem continuous_oddRetraction : Continuous (C.oddRetraction w hp P) :=
  (C.continuous_oddHeisenberg w hp P).comp (C.continuous_oddCoordinate w hp P)

theorem isChart_oddParam : HeisenbergShell.IsChart (C.oddParam w hp P) P.tau where
  mul_apply a t a' t' := Subtype.ext (by
    rw [Subgroup.coe_mul, oddParam_apply, oddParam_apply, oddParam_apply,
      oddHeisenberg, oddHeisenberg, oddHeisenberg, ← map_mul, P.heisElement_mul])
  ord_le := P.ord_le_tau

theorem oddParam_mem_K_iff (x : C.unitary.B w × L) :
    (C.oddParam w hp P x : C.G) ∈ C.K.subgroup ↔
      x ∈ HeisenbergShell.level (C.unitary.B w) L 0 := by
  rcases x with ⟨a, t⟩
  rw [oddParam_apply, oddHeisenberg]
  refine ⟨fun h => ?_, fun h => C.oddEmbedding_mem_K w hp
    ((P.heisElement_mem_integralMatrices_iff a t).mpr h)⟩
  have hb := ((mem_integralMatrices_iff _).mp ((C.mem_K_iff_integralMatrices _).mp h w)).1
    (oddTriple hp 0) (oddTriple hp 2)
  rw [C.oddEmbedding_entry w hp, P.heisElement_coe, upperThree_val] at hb
  rw [P.mem_level_iff]
  simpa using (FML.ord_nonneg_iff_mem_integer (C.unitary.B w) (P.heisCorner a t)).mpr hb

/-- The image in the similitude torus of the coroot `x ↦ diag(ι x, 1, ι x⁻¹)`. -/
def oddCoroot : Lˣ →* C.principalSeriesBorel.borel.M :=
  ((C.oddEmbedding w hp).comp P.coroot).codRestrict _ fun x =>
    C.oddEmbedding_mem_T w hp (by rw [P.coroot_coe]; exact torusThree_isDiag _)

theorem oddCoroot_coe (x : Lˣ) :
    (C.oddCoroot w hp P x : C.G) = C.oddEmbedding w hp (P.coroot x) := rfl

theorem oddCoroot_conj (x : Lˣ) (a : C.unitary.B w) (t : L) :
    (C.oddCoroot w hp P x : C.G) * C.oddHeisenberg w hp P a t *
        (C.oddCoroot w hp P x : C.G)⁻¹ =
      C.oddHeisenberg w hp P (P.embed x * a) ((x : L) ^ 2 * t) := by
  rw [oddCoroot_coe, oddHeisenberg, oddHeisenberg, ← map_inv (C.oddEmbedding w hp),
    ← map_mul (C.oddEmbedding w hp), ← map_mul (C.oddEmbedding w hp),
    P.coroot_conj_heisElement]

theorem leviConj_oddCoroot (x : Lˣ) :
    C.principalSeriesBorel.leviConj (C.middleRep w p).element (C.oddCoroot w hp P x) =
      (C.oddCoroot w hp P x)⁻¹ := by
  apply Subtype.ext
  rw [PrincipalSeries.BorelData.leviConj_apply, oddCoroot_coe, oddRep_inv_conj,
    P.swap_conj_coroot, map_inv, Subgroup.coe_inv, oddCoroot_coe]

theorem oddCoroot_mem_K (v : Lˣ) (hv : FML.ord L (v : L) = 0) :
    (C.oddCoroot w hp P v : C.G) ∈ C.K.subgroup := by
  obtain ⟨hin, hinv⟩ := UnramifiedFixedFieldParameter.mem_integer_of_ord_eq_zero
    ((P.ord_embed (v : L)).trans hv)
  rw [oddCoroot_coe]
  apply C.oddEmbedding_mem_K w hp
  rw [P.coroot_coe, torusThree_apply]
  apply diagThree_mem_integralMatrices hin hinv (Subring.one_mem _)
  · simp
  · simpa only [Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] using hinv
  · simpa only [Units.val_inv_eq_inv_val, Units.coe_map, inv_inv, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] using hin

/-- On the shell between levels `m` and `m + 1`, the torus factor of `s⁻¹ e(a,t)`
can be taken to be the coroot of `ϖ_L ^ (m + 1)`. -/
theorem oddRep_inv_mul_oddHeisenberg (m : ℕ) {a : C.unitary.B w} {t : L}
    (hmem : (a, t) ∈ HeisenbergShell.level (C.unitary.B w) L (m + 1))
    (hnot : (a, t) ∉ HeisenbergShell.level (C.unitary.B w) L m) :
    ∃ y : Lˣ, FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ) ∧
      ∃ u ∈ C.N, ∃ k ∈ C.K.subgroup,
        ((C.middleRep w p).element : C.G)⁻¹ * C.oddHeisenberg w hp P a t =
          u * (C.oddCoroot w hp P y : C.G) * k := by
  rw [P.mem_level_iff] at hmem hnot
  have hb : FML.ord (C.unitary.B w) (P.heisCorner a t) =
      ((-((m + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) := by
    have hne : FML.ord (C.unitary.B w) (P.heisCorner a t) ≠ ⊤ := by
      intro h
      exact hnot (h ▸ le_top)
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [← hj] at hmem hnot ⊢
    have hlow : -((m + 1 : ℕ) : ℤ) ≤ j := by exact_mod_cast hmem
    have hhigh : j < -(m : ℤ) := by exact_mod_cast not_le.mp hnot
    exact_mod_cast (show j = -((m + 1 : ℕ) : ℤ) by omega)
  let y : Lˣ := Units.mk0 (LocalField.uniformizer L) (LocalField.uniformizer_ne_zero L) ^ (m + 1)
  have hy : FML.ord L (y : L) = (((m + 1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [show (y : L) = LocalField.uniformizer L ^ (m + 1) by rfl,
      (FML.ord L).map_pow, LocalField.ord_uniformizer]
    simp
  obtain ⟨U, k, hU, hk, h⟩ := P.exists_swap_inv_mul_heisElement hb hy
  refine ⟨y, hy, C.oddEmbedding w hp U, C.oddEmbedding_mem_N w hp hU,
    C.oddEmbedding w hp k, C.oddEmbedding_mem_K w hp hk, ?_⟩
  rw [middleRep_element, ← C.oddEmbedding_swap w hp, oddHeisenberg, oddCoroot_coe,
    ← map_inv (C.oddEmbedding w hp), ← map_mul (C.oddEmbedding w hp),
    ← map_mul (C.oddEmbedding w hp), ← map_mul (C.oddEmbedding w hp), h]

/-- The value of the unramified character on the odd middle coroot at a uniformizer. -/
abbrev oddCorootValue (χ : C.principalSeriesBorel.UnramifiedCharacter) : ℂ :=
  (χ.toMonoidHom (C.oddCoroot w hp P (Units.mk0 (LocalField.uniformizer L)
    (LocalField.uniformizer_ne_zero L))) : ℂ)

/-- The spherical factor of the odd middle reflection with fixed-field residue cardinality `q`.
The two numerator factors come from the roots of the nonreduced rank-one system. -/
def oddMiddleFactor (q : ℕ) (z : ℂ) : ℂ :=
  (1 - ((q : ℂ) ^ 2)⁻¹ * z) * (1 + (q : ℂ)⁻¹ * z) / (1 - z ^ 2)

/-- The spherical integral for the middle reflection of an odd fixed factor, given the
half-modulus identity for its intertwining radical. -/
theorem hasSphericalIntegral_oddMiddleStep
    (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.middleRep w p).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.middleRep w p) m : NNReal) : ℝ) : ℂ) =
        C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.oddCorootValue w hp P χ‖ < 1) :
    hB.HasSphericalIntegral (C.middleRep w p) χ
      (oddMiddleFactor (LocalField.residueCardinality L) (C.oddCorootValue w hp P χ)) :=
  hB.hasSphericalIntegral_heisenberg hMop (C.middleRep w p) χ hδ (C.oddRetraction w hp P)
    (fun u _ => C.oddRetraction_mem_intertwiningRadical w hp P u)
    (fun _ hx => C.oddRetraction_eq_self w hp P hx)
    (fun _ hu _ hv => C.oddRetraction_mul w hp P hu hv)
    (fun _ hu => C.oddRetraction_eq_one_iff w hp P hu)
    (C.isChart_oddParam w hp P) (C.oddParam_mem_K_iff w hp P)
    P.residueCardinality_eq P.embed P.residueAbsoluteNNReal_embed
    (C.oddCoroot w hp P) (C.oddCoroot_conj w hp P)
    (C.leviConj_oddCoroot w hp P) (C.oddCoroot_mem_K w hp P)
    (fun m ⟨_, _⟩ hmem hnot => C.oddRep_inv_mul_oddHeisenberg w hp P m hmem hnot) hz

/-- The same integral for the absolute value of the character, evaluated at `‖z‖`. -/
theorem hasSphericalIntegral_oddMiddleStep_abs
    (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.middleRep w p).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.middleRep w p) m : NNReal) : ℝ) : ℂ) =
        C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.oddCorootValue w hp P χ‖ < 1) :
    hB.HasSphericalIntegral (C.middleRep w p) χ.abs
      (oddMiddleFactor (LocalField.residueCardinality L) (‖C.oddCorootValue w hp P χ‖ : ℂ)) :=
  hB.hasSphericalIntegral_heisenberg_abs hMop (C.middleRep w p) χ hδ (C.oddRetraction w hp P)
    (fun u _ => C.oddRetraction_mem_intertwiningRadical w hp P u)
    (fun _ hx => C.oddRetraction_eq_self w hp P hx)
    (fun _ hu _ hv => C.oddRetraction_mul w hp P hu hv)
    (fun _ hu => C.oddRetraction_eq_one_iff w hp P hu)
    (C.isChart_oddParam w hp P) (C.oddParam_mem_K_iff w hp P)
    P.residueCardinality_eq P.embed P.residueAbsoluteNNReal_embed
    (C.oddCoroot w hp P) (C.oddCoroot_conj w hp P)
    (C.leviConj_oddCoroot w hp P) (C.oddCoroot_mem_K w hp P)
    (fun m ⟨_, _⟩ hmem hnot => C.oddRep_inv_mul_oddHeisenberg w hp P m hmem hnot) hz

/-- In the similitude Borel, the odd middle reflection has spherical scalar
`(1 - q⁻² z)(1 + q⁻¹ z) / (1 - z²)` for `‖z‖ < 1`. -/
theorem principalSeriesBorel_hasSphericalIntegral_oddMiddleStep
    (h2 : IsUnit (2 : S)) (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.oddCorootValue w hp P χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.middleRep w p) χ
      (oddMiddleFactor (LocalField.residueCardinality L) (C.oddCorootValue w hp P χ)) :=
  C.hasSphericalIntegral_oddMiddleStep w hp P (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

/-- The absolute-value companion of the odd middle reflection integral in the similitude Borel. -/
theorem principalSeriesBorel_hasSphericalIntegral_oddMiddleStep_abs
    (h2 : IsUnit (2 : S)) (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.oddCorootValue w hp P χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.middleRep w p) χ.abs
      (oddMiddleFactor (LocalField.residueCardinality L) (‖C.oddCorootValue w hp P χ‖ : ℂ)) :=
  C.hasSphericalIntegral_oddMiddleStep_abs w hp P (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

end Param

end Rep

end SimilitudeModel

end

end Langlands.BaseChange.Unitary

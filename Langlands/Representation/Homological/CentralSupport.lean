import Langlands.Representation.Homological.SupportedDualShift

/-! # Support modulo the centre and integer coordinates -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pointwise
universe u v w

namespace Langlands.SmoothRep.SupportCondition

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Containment in a compact set times the abstract centre. -/
def modCenter (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    SupportCondition G where
  Small s := ∃ K : Set G, IsCompact K ∧ s ⊆ K * (Subgroup.center G : Set G)
  empty := ⟨∅, isCompact_empty, Set.empty_subset _⟩
  mono h := fun ⟨K, hK, t⟩ => ⟨K, hK, h.trans t⟩
  union := by
    rintro s t ⟨K, hK, hs⟩ ⟨L, hL, ht⟩
    refine ⟨K ∪ L, hK.union hL, ?_⟩
    rintro x (hx|hx)
    · obtain ⟨k, hk, z, hz, rfl⟩ := hs hx
      exact ⟨k, Or.inl hk, z, hz, rfl⟩
    · obtain ⟨k, hk, z, hz, rfl⟩ := ht hx
      exact ⟨k, Or.inr hk, z, hz, rfl⟩
  left := by
    rintro g s ⟨K, hK, hs⟩
    refine ⟨_, (Homeomorph.mulLeft g).isCompact_preimage.mpr hK, ?_⟩
    intro x hx
    obtain ⟨k, hk, z, hz, he⟩ := hs hx
    refine ⟨g⁻¹ * k, ?_, z, hz, ?_⟩
    · change g * (g⁻¹ * k) ∈ K
      rwa [mul_inv_cancel_left]
    · dsimp only at he ⊢
      rw [mul_assoc, he, inv_mul_cancel_left]
  right := by
    rintro g s ⟨K, hK, hs⟩
    refine ⟨_, (Homeomorph.mulRight g).isCompact_preimage.mpr hK, ?_⟩
    intro x hx
    obtain ⟨k, hk, z, hz, he⟩ := hs hx
    refine ⟨k * g⁻¹, ?_, z, hz, ?_⟩
    · change k * g⁻¹ * g ∈ K
      rwa [inv_mul_cancel_right]
    · dsimp only at he ⊢
      rw [mul_assoc, Subgroup.mem_center_iff.mp hz, ← mul_assoc, he, mul_inv_cancel_right]

/-- Locally constant integer coordinates detecting all noncompact directions
in the centre, with a central translation in each coordinate direction. -/
structure CentralCoordinates (G : Type u) [Group G] [TopologicalSpace G] (ι : Type w) where
  height : ι → G → ℤ
  mul : ∀ i x y, height i (x * y) = height i x + height i y
  lc : ∀ i, IsLocallyConstant (height i)
  axis : ι → Subgroup.center G
  pos : ∀ i, 0 < height i (axis i)
  off : ∀ i j, i ≠ j → height i (axis j) = 0
  kernel : IsCompact {g : G | g ∈ Subgroup.center G ∧ ∀ i, height i g = 0}

namespace CentralCoordinates

variable {ι : Type w} (C : CentralCoordinates G ι)

omit [IsTopologicalGroup G] in
private theorem one (i : ι) : C.height i 1 = 0 := by
  have h := C.mul i 1 1
  rw [one_mul] at h
  omega

omit [IsTopologicalGroup G] in
private theorem inv (i : ι) (g : G) : C.height i g⁻¹ = -C.height i g := by
  have h := C.mul i g g⁻¹
  rw [mul_inv_cancel, C.one] at h
  omega

omit [IsTopologicalGroup G] in
private theorem pow (i : ι) (g : G) (n : ℕ) : C.height i (g ^ n) = n * C.height i g := by
  induction n with
  | zero => rw [pow_zero, C.one, Nat.cast_zero, zero_mul]
  | succ n ih => rw [pow_succ, C.mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- Compact modulo the centre with finite coordinate images on `J`. -/
def bounded (J : Finset ι) : SupportCondition G where
  Small s := (modCenter G).Small s ∧ ∀ i ∈ J, (C.height i '' s).Finite
  empty := ⟨(modCenter G).empty, fun i _ => Set.finite_empty.image _⟩
  mono h t := ⟨(modCenter G).mono h t.1, fun i hi => (t.2 i hi).subset (Set.image_mono h)⟩
  union h k := ⟨(modCenter G).union h.1 k.1, fun i hi => by
    rw [Set.image_union]; exact (h.2 i hi).union (k.2 i hi)⟩
  left g {_} h := by
    refine ⟨(modCenter G).left g h.1, fun i hi => ?_⟩
    apply ((h.2 i hi).image (· - C.height i g)).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, by simp only [C.mul]; omega⟩
  right g {_} h := by
    refine ⟨(modCenter G).right g h.1, fun i hi => ?_⟩
    apply ((h.2 i hi).image (· - C.height i g)).subset
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, by simp only [C.mul]; omega⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem eq_of_small {S T : SupportCondition G} (h : ∀ s, S.Small s ↔ T.Small s) : S = T := by
  cases S
  cases T
  congr 1
  exact funext fun s => propext (h s)

theorem bounded_empty : C.bounded ∅ = modCenter G := by
  apply eq_of_small
  exact fun s => ⟨And.left, fun h => ⟨h, by simp⟩⟩

private theorem compact_fiber (a : ι → ℤ) :
    IsCompact {g : G | g ∈ Subgroup.center G ∧ ∀ i, C.height i g = a i} := by
  let s := {g : G | g ∈ Subgroup.center G ∧ ∀ i, C.height i g = a i}
  change IsCompact s
  rcases s.eq_empty_or_nonempty with he|⟨z, hz⟩
  · rw [he]; exact isCompact_empty
  have e : s = (z * ·) '' {g : G | g ∈ Subgroup.center G ∧ ∀ i, C.height i g = 0} := by
    ext g
    constructor
    · rintro ⟨hg, h⟩
      refine ⟨z⁻¹ * g, ⟨(Subgroup.center G).mul_mem ((Subgroup.center G).inv_mem hz.1) hg,
        fun i => ?_⟩, mul_inv_cancel_left _ _⟩
      rw [C.mul, C.inv, hz.2, h, neg_add_cancel]
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨(Subgroup.center G).mul_mem hz.1 hx, fun i => by rw [C.mul, h, add_zero, hz.2]⟩
  rw [e]
  exact C.kernel.image (continuous_const.mul continuous_id)

theorem bounded_univ [Fintype ι] : C.bounded Finset.univ = compact G := by
  apply eq_of_small
  intro s
  constructor
  · rintro ⟨⟨K, hK, hs⟩, h⟩
    let A (i : ι) := Set.image2 (· - ·) (C.height i '' s) (C.height i '' K)
    have hA : {a : ι → ℤ | ∀ i, a i ∈ A i}.Finite :=
      Set.Finite.pi' fun i => (h i (Finset.mem_univ i)).image2 _
        (hK.image (C.lc i).continuous).finite_of_discrete
    have hZ := hA.isCompact_biUnion fun a _ => C.compact_fiber a
    refine ⟨_, hK.mul hZ, ?_⟩
    intro x hx
    obtain ⟨k, hk, z, hz, rfl⟩ := hs hx
    refine ⟨k, hk, z, Set.mem_iUnion₂.mpr ⟨fun i => C.height i z, fun i => ?_, hz,
      fun _ => rfl⟩, rfl⟩
    exact ⟨_, ⟨_, hx, rfl⟩, _, ⟨_, hk, rfl⟩, by simp only [C.mul]; omega⟩
  · rintro ⟨K, hK, hs⟩
    refine ⟨⟨K, hK, fun x hx => ⟨x, hs hx, 1, (Subgroup.center G).one_mem, mul_one x⟩⟩,
      fun i _ => ?_⟩
    exact (hK.image (C.lc i).continuous).finite_of_discrete.subset (Set.image_mono hs)

/-- Impose a lower bound on `b` times a further height. The signs `1`
and `-1` give the two half-spaces. -/
def side (J : Finset ι) (i : ι) (b : ℤ) : SupportCondition G where
  Small s := (C.bounded J).Small s ∧ ∃ a : ℤ, ∀ x ∈ s, a ≤ b * C.height i x
  empty := ⟨(C.bounded J).empty, 0, by simp⟩
  mono := by
    rintro _ _ h ⟨hs, a, ha⟩
    exact ⟨(C.bounded J).mono h hs, a, fun x hx => ha x (h hx)⟩
  union := by
    rintro s t ⟨hs, a, ha⟩ ⟨ht, d, hd⟩
    refine ⟨(C.bounded J).union hs ht, min a d, fun x hx => ?_⟩
    exact hx.elim (fun h => (min_le_left _ _).trans (ha x h))
      (fun h => (min_le_right _ _).trans (hd x h))
  left := by
    rintro g s ⟨hs, a, ha⟩
    refine ⟨(C.bounded J).left g hs, a - b * C.height i g, fun x hx => ?_⟩
    have h := ha (g * x) hx
    rw [C.mul, mul_add] at h
    omega
  right := by
    rintro g s ⟨hs, a, ha⟩
    refine ⟨(C.bounded J).right g hs, a - b * C.height i g, fun x hx => ?_⟩
    have h := ha (x * g) hx
    rw [C.mul, mul_add] at h
    omega

/-- Cutting at height zero gives a support cover invariant on both sides
under the open kernel of the chosen coordinate. -/
def cover (J : Finset ι) (i : ι) : Cover (C.side J i 1) (C.side J i (-1)) (C.bounded J) where
  fst _ h := h.1
  snd _ h := h.1
  cut := {x | 0 ≤ C.height i x}
  stabilizer := {
    carrier := {x | C.height i x = 0}
    one_mem' := C.one i
    mul_mem' := fun {x y} (hx : C.height i x = 0) (hy : C.height i y = 0) => by
      change C.height i (x * y) = 0
      rw [C.mul, hx, hy, add_zero]
    inv_mem' := fun {x} (hx : C.height i x = 0) => by
      change C.height i x⁻¹ = 0
      rw [C.inv, hx, neg_zero]
    isOpen' := (C.lc i).isOpen_fiber 0 }
  left k g := by
    have h : C.height i k = 0 := k.property
    change 0 ≤ C.height i ((k : G)⁻¹ * g) ↔ 0 ≤ C.height i g
    rw [C.mul, C.inv, h, neg_zero, zero_add]
  right k g := by
    have h : C.height i k = 0 := k.property
    change 0 ≤ C.height i (g * (k : G)) ↔ 0 ≤ C.height i g
    rw [C.mul, h, add_zero]
  inside s h := ⟨(C.bounded J).mono Set.inter_subset_left h, 0, fun x hx => by
    rw [one_mul]; exact hx.2⟩
  outside s h := ⟨(C.bounded J).mono Set.sdiff_subset h, 0, fun x hx => by
    rw [neg_one_mul]; exact neg_nonneg.mpr (le_of_not_ge hx.2)⟩

theorem bounded_insert [DecidableEq ι] (J : Finset ι) (i : ι) (s : Set G) :
    (C.bounded (insert i J)).Small s ↔ (C.side J i 1).Small s ∧ (C.side J i (-1)).Small s := by
  constructor
  · rintro ⟨hs, h⟩
    have hJ : (C.bounded J).Small s := ⟨hs, fun j hj => h j (Finset.mem_insert_of_mem hj)⟩
    have hi := h i (Finset.mem_insert_self _ _)
    obtain ⟨a, ha⟩ := hi.bddBelow
    obtain ⟨b, hb⟩ := hi.bddAbove
    exact ⟨⟨hJ, a, fun x hx => by rw [one_mul]; exact ha ⟨x, hx, rfl⟩⟩,
      hJ, -b, fun x hx => by rw [neg_one_mul]; exact neg_le_neg (hb ⟨x, hx, rfl⟩)⟩
  · rintro ⟨⟨hJ, a, ha⟩, _, b, hb⟩
    refine ⟨hJ.1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · apply (Set.finite_Icc a (-b)).subset
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simpa using ha x hx, by simpa using neg_le_neg (hb x hx)⟩
    · exact hJ.2 j hj

private theorem ray {J : Finset ι} {i : ι} {b : ℤ} (z : Subgroup.center G)
    (hp : 0 < b * C.height i z) (hz : ∀ j ∈ J, C.height j z = 0) :
    (C.side J i b).Ray z where
  escape := by
    rintro s ⟨_, a, ha⟩
    refine ⟨(-a).toNat + 1, fun n hn h => ?_⟩
    have he := ha _ h
    rw [C.inv, C.pow, mul_neg, mul_left_comm] at he
    have hl : (n : ℤ) * 1 ≤ n * (b * C.height i z) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    omega
  extend := by
    rintro s ⟨⟨⟨K, hK, hs⟩, hJ⟩, a, ha⟩
    refine ⟨⟨⟨K, hK, ?_⟩, ?_⟩, a, ?_⟩
    · rintro x ⟨n, hn⟩
      obtain ⟨k, hk, y, hy, he⟩ := hs hn
      refine ⟨k, hk, y * (z : G) ^ n,
        (Subgroup.center G).mul_mem hy ((Subgroup.center G).pow_mem z.property n), ?_⟩
      dsimp only at he ⊢
      rw [← mul_assoc, he, inv_mul_cancel_right]
    · intro j hj
      apply (hJ j hj).subset
      rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
      exact ⟨_, hn, by rw [C.mul, C.inv, C.pow, hz j hj, mul_zero, neg_zero, add_zero]⟩
    · rintro x ⟨n, hn⟩
      have h := ha _ hn
      rw [C.mul, C.inv, C.pow, mul_add, mul_neg, mul_left_comm b (n : ℤ)] at h
      have h0 := mul_nonneg (Int.natCast_nonneg n) hp.le
      omega

theorem ray_pos {J : Finset ι} {i : ι} (hi : i ∉ J) :
    (C.side J i 1).Ray (C.axis i) :=
  C.ray (C.axis i) (by rw [one_mul]; exact C.pos i)
    (fun j hj => C.off j i (fun h => hi (h ▸ hj)))

theorem ray_neg {J : Finset ι} {i : ι} (hi : i ∉ J) :
    (C.side J i (-1)).Ray ((C.axis i)⁻¹ : Subgroup.center G) := by
  apply C.ray
  · change 0 < -1 * C.height i (C.axis i : G)⁻¹
    rw [C.inv, neg_one_mul, neg_neg]
    exact C.pos i
  · intro j hj
    change C.height j (C.axis i : G)⁻¹ = 0
    rw [C.inv, C.off j i (fun h => hi (h ▸ hj)), neg_zero]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]

/-- Release one bound for each index in `J`. The isomorphisms are natural
on finite length for each chosen order of the coordinates. -/
theorem shift (J : Finset ι) :
    (∀ n : ℕ, n < J.card → ∀ X : (finiteLengthProperty.{u,max u v} G).FullSubcategory,
      IsZero (((C.bounded J).dual.rightDerived n).obj (op X.obj))) ∧
    ∀ q : ℕ, Nonempty
      ((finiteLengthProperty.{u,max u v} G).ι.op ⋙ (C.bounded J).dual.rightDerived (J.card + q) ≅
        (finiteLengthProperty.{u,max u v} G).ι.op ⋙ (modCenter G).dual.rightDerived q) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [C.bounded_empty, Finset.card_empty]
    exact ⟨fun n h => (Nat.not_lt_zero n h).elim, fun q => by rw [zero_add]; exact ⟨Iso.refl _⟩⟩
  | @insert i J hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    have e := (C.cover J i).shiftIso.{u,v} (C.bounded_insert J i) (C.ray_pos hi) (C.ray_neg hi)
    constructor
    · rintro (_|n) h X
      · exact (C.ray_pos hi).isZero_zero (C.ray_neg hi) (C.bounded_insert J i) X.obj X.property
      · exact (ih.1 n (Nat.lt_of_succ_lt_succ h) X).of_iso ((e n).app (op X))
    · intro q
      rw [Nat.add_right_comm J.card 1 q]
      obtain ⟨f⟩ := ih.2 q
      exact ⟨e _ ≪≫ f⟩

end CentralCoordinates

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]

/-- Derived form of the evaluation isomorphism with compact support. -/
def regularExtIso (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] (n : ℕ) :
    regularExt.{u,v} G n ≅ (compact G).dual.rightDerived n where
  hom := (compactIso.{u,v} G).inv.rightDerived n
  inv := (compactIso.{u,v} G).hom.rightDerived n
  hom_inv_id := by
    unfold regularExt
    rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]
  inv_hom_id := by
    unfold regularExt
    rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]

/-- The central contribution to regular Ext. For `r` independent central
directions, Ext vanishes below `r` and above that threshold it is calculated
by the dual with support compact modulo the centre, shifted by `r`. -/
theorem CentralCoordinates.regularExt_shift {ι : Type w} [Fintype ι] (C : CentralCoordinates G ι) :
    (∀ n : ℕ, n < Fintype.card ι → ∀ X : (finiteLengthProperty.{u,max u v} G).FullSubcategory,
      IsZero ((regularExt.{u,v} G n).obj (op X.obj))) ∧
    ∀ q : ℕ, Nonempty
      ((finiteLengthProperty.{u,max u v} G).ι.op ⋙ regularExt.{u,v} G (Fintype.card ι + q) ≅
        (finiteLengthProperty.{u,max u v} G).ι.op ⋙ (modCenter G).dual.rightDerived q) := by
  have h := C.shift.{u,v,w} Finset.univ
  rw [C.bounded_univ, Finset.card_univ] at h
  refine ⟨fun n hn X => (h.1 n hn X).of_iso ((regularExtIso G n).app (op X.obj)), fun q => ?_⟩
  obtain ⟨e⟩ := h.2 q
  exact ⟨Functor.isoWhiskerLeft _ (regularExtIso G _) ≪≫ e⟩

end Langlands.SmoothRep.SupportCondition

import Langlands.Group.GL.MirabolicProjection
import Langlands.Representation.Whittaker.UpperUnipotentCoinvariantReduction
import Langlands.Representation.Whittaker.UpperUnipotentCharacterFactorization
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof
import Langlands.Representation.Derivative.MinusVanishing
import Mathlib.Topology.LocalAtTarget

/-! # Rank reduction and two-block radicals in the mirabolic group -/

noncomputable section

namespace Langlands.KazhdanPatterson.MirabolicRank

open GeneralLinear (mirabolic BlockShape)
open GeneralLinear.Mirabolic
open ProductLeviChamber (twoBlock twoBlock_index_val)
open Whittaker
open UpperUnipotentCharacter (successorUnipotent)
open Classification.SupercuspidalDerivativeVanishing (IsBlockUnipotent)
open RankinSelberg (lastRow lastRow_mul_eq_vecMul)
open scoped Matrix

universe u

section Matrices

variable {F : Type u} [Field F] {N m k : ℕ}

private theorem index_lt_cut (hm : 0 < m) (hmN : m < N)
    {i : Fin (twoBlock N m hm hmN).length} (x : Fin ((twoBlock N m hm hmN).size i)) :
    ((twoBlock N m hm hmN).index i x).val < m ↔ i.val = 0 := by
  rw [twoBlock_index_val]
  split
  · rename_i hi
    have hi' : i = ⟨0, by change 0 < 2; omega⟩ := Fin.ext hi
    have hs : (twoBlock N m hm hmN).size i = m := by rw [hi']; rfl
    exact ⟨fun _ => hi, fun _ => by simpa [hs] using x.isLt⟩
  · omega

theorem mem_parabolic_of_lower_left_zero (hm : 0 < m) (hmN : m < N)
    {g : GeneralLinear N F}
    (hg : ∀ i j : Fin N, m ≤ i.val → j.val < m → g.val i j = 0) :
    g ∈ (twoBlock N m hm hmN).parabolic F := by
  rw [BlockShape.mem_parabolic_iff]
  intro i j x y hji
  have hi : i.val ≠ 0 := by have := hji; omega
  have hj : j.val = 0 := by
    have hi2 : i.val < 2 := i.isLt
    have hji' : j.val < i.val := hji
    omega
  exact hg _ _ (Nat.le_of_not_gt fun h => hi ((index_lt_cut hm hmN x).mp h))
    ((index_lt_cut hm hmN y).mpr hj)

theorem mem_twoBlock_of_isBlockUnipotent (hm : 0 < m) (hmN : m < N)
    {g : GeneralLinear N F} (hg : IsBlockUnipotent m g) :
    g ∈ (twoBlock N m hm hmN).unipotentSubgroup F := by
  rw [BlockShape.mem_unipotentSubgroup_iff]
  refine ⟨mem_parabolic_of_lower_left_zero hm hmN (fun i j hi hj => ?_), ?_⟩
  · rw [hg i j (Or.inl hj), ite_eq_right]
    rintro rfl
    omega
  · intro i x y
    rw [hg _ _ (by
      by_cases hi : i.val = 0
      · exact Or.inl ((index_lt_cut hm hmN y).mpr hi)
      · exact Or.inr (Nat.le_of_not_gt fun h => hi ((index_lt_cut hm hmN x).mp h)))]
    simp [((twoBlock N m hm hmN).index i).injective.eq_iff]

theorem successorUnipotent_mem_twoBlock (hm : 0 < m) (hmk : m < k + 1)
    (u : GeneralLinear.upperUnipotent (k + 1) F)
    (hu : u.val ∈ (twoBlock (k + 1) m hm hmk).unipotentSubgroup F) :
    (successorUnipotent k u).val ∈
      (twoBlock (k + 2) m hm (by omega)).unipotentSubgroup F := by
  apply mem_twoBlock_of_isBlockUnipotent
  have hu' := Whittaker.UpperUnipotentCoinvariant.isBlockUnipotent_of_mem_cutShape hm hmk hu
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro _
    simp [eq_comm]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      rw [UpperUnipotentCharacter.successorUnipotent_last, ite_eq_right (Fin.castSucc_ne_last i)]
    · intro hij
      simpa only [UpperUnipotentCharacter.successorUnipotent_first, Fin.castSucc_inj]
        using hu' i j hij

theorem radicalElement_mem_twoBlock (hm : 0 < m) (hmk : m < k + 2)
    (c : Fin (k + 1) → F) (hc : ∀ i, m ≤ i.val → c i = 0) :
    (radicalElement c).val.val ∈ (twoBlock (k + 2) m hm hmk).unipotentSubgroup F := by
  apply mem_twoBlock_of_isBlockUnipotent
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro _
    simp [eq_comm]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro hij
      rw [radicalElement_last, ite_eq_right (Fin.castSucc_ne_last i)]
      exact hc i (hij.resolve_left (by change ¬ k + 1 < m; omega))
    · intro _
      simp [radicalElement_first]

theorem radicalElement_mem_parabolic (hm : 0 < m) (hmk : m < k + 2)
    (c : Fin (k + 1) → F) :
    (radicalElement c).val.val ∈ (twoBlock (k + 2) m hm hmk).parabolic F := by
  apply mem_parabolic_of_lower_left_zero
  intro i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro _ hj
    exact (show ¬ k + 1 < m by omega) hj |>.elim
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro _ _
      simp [(Fin.castSucc_ne_last j).symm]
    · intro hi hj
      simp [radicalElement_first, show i ≠ j by
        rintro rfl
        exact (Nat.not_lt_of_ge hi) hj]

theorem twoBlock_conj_mem (hm : 0 < m) (hmN : m < N) {g x : GeneralLinear N F}
    (hg : g ∈ (twoBlock N m hm hmN).parabolic F)
    (hx : x ∈ (twoBlock N m hm hmN).unipotentSubgroup F) :
    g * x * g⁻¹ ∈ (twoBlock N m hm hmN).unipotentSubgroup F := by
  obtain ⟨y, hy, rfl⟩ := hx
  let g' : (twoBlock N m hm hmN).parabolic F := ⟨g, hg⟩
  exact ⟨g' * y * g'⁻¹, Subgroup.Normal.conj_mem inferInstance y hy g', rfl⟩

theorem levi_mem_parabolic_of_lower_left_zero (hm : 0 < m) (hmk : m < k + 2)
    (A : GeneralLinear (k + 1) F)
    (hA : ∀ i j : Fin (k + 1), m ≤ i.val → j.val < m → A.val i j = 0) :
    (levi A).val ∈ (twoBlock (k + 2) m hm hmk).parabolic F := by
  apply mem_parabolic_of_lower_left_zero
  intro i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · intro _ hj
    exact (show ¬ k + 1 < m by omega) hj |>.elim
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · intro _ _
      simp [levi_bottom]
    · exact fun hi hj => (levi_first A i j).trans (hA i j hi hj)

/-- Every nonzero row supported on the second block has a representative in the block
diagonal Levi, with the identity first block. -/
theorem exists_lastRow_of_support (a : Fin (k + 1) → F) (ha : a ≠ 0)
    (hs : ∀ i, i.val < m → a i = 0) (hmk : m < k + 1) :
    ∃ A : GeneralLinear (k + 1) F, lastRow A = a ∧
      ∀ i j : Fin (k + 1), m ≤ i.val → j.val < m → A.val i j = 0 := by
  let b := k - m
  have hdim : m + (b + 1) = k + 1 := by dsimp [b]; omega
  let e := finCongr hdim
  let a' : Fin (b + 1) → F := fun j => a (e (j.natAdd m))
  have ha' : a' ≠ 0 := by
    intro hz
    apply ha
    funext j
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · exact hs _ (by simp [e])
    · exact congrFun hz j
  obtain ⟨B, hB⟩ := Derivative.Mirabolic.exists_lastRow_eq_of_ne_zero a' ha'
  let A := GeneralLinear.reindex (R := F) e (GeneralLinear.blockSum
    ((1 : GeneralLinear m F), B))
  have hel : e ((Fin.last b).natAdd m) = Fin.last k := Fin.ext (by
    change m + b = k
    omega)
  refine ⟨A, funext fun j => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · rw [lastRow, ← hel]
      change (GeneralLinear.blockSum ((1 : GeneralLinear m F), B)).val
        (e.symm (e ((Fin.last b).natAdd m))) (e.symm (e (j.castAdd (b + 1)))) = _
      rw [e.symm_apply_apply, e.symm_apply_apply, GeneralLinear.blockSum_apply_right_left,
        hs _ (by simp [e])]
    · rw [lastRow, ← hel]
      change (GeneralLinear.blockSum ((1 : GeneralLinear m F), B)).val
        (e.symm (e ((Fin.last b).natAdd m))) (e.symm (e (j.natAdd m))) = a' j
      rw [e.symm_apply_apply, e.symm_apply_apply, GeneralLinear.blockSum_apply_right]
      exact congrFun hB j
  · intro i j hi hj
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact (Nat.not_lt_of_ge hi (by simp [e])).elim
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
    · change (GeneralLinear.blockSum ((1 : GeneralLinear m F), B)).val
        (e.symm (e (i.natAdd m))) (e.symm (e (j.castAdd (b + 1)))) = 0
      rw [e.symm_apply_apply, e.symm_apply_apply, GeneralLinear.blockSum_apply_right_left]
    · have h : m + j.val < m := hj
      omega

theorem conj_radicalElement (g : mirabolic k F) (c : Fin k → F) :
    g * (radicalElement c).val * g⁻¹ = (radicalElement ((projection g).val *ᵥ c)).val := by
  have hg := eq_radicalElement_mul_levi g
  have hc : ∀ c d : Fin k → F, Commute (radicalElement c).val (radicalElement d).val := by
    intro c d
    exact congrArg (fun x : radical k F => x.val) (by
      show radicalElement c * radicalElement d = radicalElement d * radicalElement c
      rw [← radicalElement_add, ← radicalElement_add, add_comm c d])
  conv_lhs => rw [hg]
  calc
    _ = (radicalElement (lastColumn g)).val *
        (levi (projection g) * (radicalElement c).val * (levi (projection g))⁻¹) *
        (radicalElement (lastColumn g)).val⁻¹ := by group
    _ = _ := by
      rw [levi_conjugate_radicalElement, (hc _ _).eq, mul_assoc, mul_inv_cancel, mul_one]

end Matrices

section Covers

variable {F : Type u} [Field F] [TopologicalSpace F]
  {k : ℕ} {E : Type u} [Group E] [TopologicalSpace E]

/-- The projection and the split upper unipotent action used at one mirabolic rank. -/
structure Cover (F : Type u) [Field F] [TopologicalSpace F] (k : ℕ)
    (E : Type u) [Group E] [TopologicalSpace E] where
  proj : E →* mirabolic k F
  continuous_proj : Continuous proj
  isOpenMap_proj : IsOpenMap proj
  surjective_proj : Function.Surjective proj
  lift : GeneralLinear.upperUnipotent (k + 1) F →* E
  continuous_lift : Continuous lift
  proj_lift (u) : (proj (lift u)).val = u.val
  conj_lift (x : E) (u v : GeneralLinear.upperUnipotent (k + 1) F)
      (h : (proj x).val * u.val * (proj x).val⁻¹ = v.val) :
    x * lift u * x⁻¹ = lift v

namespace Cover

variable (C : Cover F k E)

/-- The linear part of a lifted mirabolic element acts on the last column. -/
def linearPart : E →* GeneralLinear k F :=
  projection.comp C.proj

/-- The last-column group, lifted by the upper unipotent splitting. -/
def column : radical k F →* E :=
  C.lift.comp radicalToUpperUnipotent

theorem continuous_column : Continuous C.column :=
  C.continuous_lift.comp continuous_radicalToUpperUnipotent

@[simp] theorem proj_column (u : radical k F) : C.proj (C.column u) = u.val :=
  Subtype.ext (C.proj_lift (radicalToUpperUnipotent u))

theorem conj_column (g : E) (u : radical k F) :
    g * C.column u * g⁻¹ =
      C.column (radicalElement ((C.linearPart g).val *ᵥ radicalCoordinates u)) := by
  apply C.conj_lift
  have h := conj_radicalElement (C.proj g) (radicalCoordinates u)
  rw [radicalElement_coordinates] at h
  exact congrArg Subtype.val h

/-- The lifted radical of the standard two-block parabolic. -/
def cut (m : ℕ) (hm : 0 < m) (hmk : m < k + 1) : Subgroup E :=
  (((twoBlock (k + 1) m hm hmk).unipotentSubgroup F).comap
    (GeneralLinear.upperUnipotent (k + 1) F).subtype).map C.lift

theorem mem_cut_iff (m : ℕ) (hm : 0 < m) (hmk : m < k + 1) (x : E) :
    x ∈ C.cut m hm hmk ↔
      ∃ u : GeneralLinear.upperUnipotent (k + 1) F,
        u.val ∈ (twoBlock (k + 1) m hm hmk).unipotentSubgroup F ∧ C.lift u = x :=
  Iff.rfl

theorem conj_mem_cut (m : ℕ) (hm : 0 < m) (hmk : m < k + 1) {g x : E}
    (hg : (C.proj g).val ∈ (twoBlock (k + 1) m hm hmk).parabolic F)
    (hx : x ∈ C.cut m hm hmk) : g * x * g⁻¹ ∈ C.cut m hm hmk := by
  obtain ⟨u, hu, rfl⟩ := (C.mem_cut_iff m hm hmk x).mp hx
  have hv := twoBlock_conj_mem hm hmk hg hu
  let v : GeneralLinear.upperUnipotent (k + 1) F :=
    ⟨_, Classification.SupercuspidalDerivativeVanishing.mem_upperUnipotent_of_isBlockUnipotent
      (Whittaker.UpperUnipotentCoinvariant.isBlockUnipotent_of_mem_cutShape hm hmk hv)⟩
  exact (C.mem_cut_iff m hm hmk _).mpr ⟨v, hv, (C.conj_lift g u v rfl).symm⟩

end Cover

/-- The subgroup over the embedded smaller mirabolic group. -/
abbrev Cover.predecessorSubgroup (C : Cover F (k + 1) E) : Subgroup E :=
  (successorSubgroup k F).comap C.proj

private def Cover.predecessorProjection (C : Cover F (k + 1) E) :
    C.predecessorSubgroup →* mirabolic k F :=
  successorEquiv.symm.toMonoidHom.comp
    ((C.proj.comp C.predecessorSubgroup.subtype).codRestrict _ fun x => x.property)

private theorem Cover.successor_predecessorProjection (C : Cover F (k + 1) E)
    (x : C.predecessorSubgroup) : successor (C.predecessorProjection x) = C.proj x.val :=
  congrArg Subtype.val (successorEquiv.apply_symm_apply ⟨C.proj x.val, x.property⟩)

private theorem continuous_successorUnipotent :
    Continuous (successorUnipotent k (F := F)) := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (continuous_levi.comp continuous_subtype_val)

/-- Restriction of the splitting and projection to the smaller mirabolic preimage. -/
def Cover.predecessor (C : Cover F (k + 1) E) : Cover F k C.predecessorSubgroup where
  proj := C.predecessorProjection
  continuous_proj := (successorContinuousEquiv (n := k) (F := F)).continuous_invFun.comp
    ((C.continuous_proj.comp continuous_subtype_val).subtype_mk _)
  isOpenMap_proj := by
    change IsOpenMap ((successorContinuousEquiv (n := k) (F := F)).symm ∘
      (successorSubgroup k F : Set (mirabolic (k + 1) F)).restrictPreimage C.proj)
    exact (successorContinuousEquiv (n := k) (F := F)).symm.toHomeomorph.isOpenMap.comp
      (C.isOpenMap_proj.restrictPreimage _)
  surjective_proj := by
    intro x
    obtain ⟨y, hy⟩ := C.surjective_proj (successor x)
    have hmem : y ∈ C.predecessorSubgroup := show C.proj y ∈ successorSubgroup k F from
      ⟨x, hy.symm⟩
    refine ⟨⟨y, hmem⟩, successor_injective ?_⟩
    rw [C.successor_predecessorProjection]
    exact hy
  lift := (C.lift.comp (successorUnipotent k)).codRestrict _ fun u => by
    change C.proj (C.lift (successorUnipotent k u)) ∈ successorSubgroup k F
    exact ⟨⟨u.val, GeneralLinear.upperUnipotent_le_mirabolic u.property⟩,
      Subtype.ext (C.proj_lift (successorUnipotent k u)).symm⟩
  continuous_lift := (C.continuous_lift.comp continuous_successorUnipotent).subtype_mk _
  proj_lift u := by
    have h := C.successor_predecessorProjection
      ⟨C.lift (successorUnipotent k u), by
        exact ⟨⟨u.val, GeneralLinear.upperUnipotent_le_mirabolic u.property⟩,
          Subtype.ext (C.proj_lift (successorUnipotent k u)).symm⟩⟩
    let u' : mirabolic k F := ⟨u.val, GeneralLinear.upperUnipotent_le_mirabolic u.property⟩
    have h' : C.proj (C.lift (successorUnipotent k u)) = successor u' :=
      Subtype.ext (C.proj_lift (successorUnipotent k u))
    exact congrArg (fun x : mirabolic k F => x.val) (successor_injective (h.trans h'))
  conj_lift g u v huv := by
    apply Subtype.ext
    apply C.conj_lift g.val (successorUnipotent k u) (successorUnipotent k v)
    have he : C.predecessorProjection g *
          (⟨u.val, GeneralLinear.upperUnipotent_le_mirabolic u.property⟩ : mirabolic k F) *
          (C.predecessorProjection g)⁻¹ =
        ⟨v.val, GeneralLinear.upperUnipotent_le_mirabolic v.property⟩ := Subtype.ext huv
    have he' := congrArg (fun x : mirabolic k F => (successor x).val) he
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv,
      C.successor_predecessorProjection] at he'
    exact he'

@[simp] theorem Cover.predecessor_lift_val (C : Cover F (k + 1) E)
    (u : GeneralLinear.upperUnipotent (k + 1) F) :
    (C.predecessor.lift u).val = C.lift (successorUnipotent k u) :=
  rfl

theorem Cover.successor_predecessor_proj (C : Cover F (k + 1) E)
    (g : C.predecessorSubgroup) : successor (C.predecessor.proj g) = C.proj g.val :=
  C.successor_predecessorProjection g

theorem Cover.factor_lastRow_stabilizer (C : Cover F (k + 1) E) (g : E)
    (hg : lastRow (C.linearPart g) = lastRow (1 : GeneralLinear (k + 1) F)) :
    ∃ (d : radical (k + 1) F) (z : C.predecessorSubgroup), g = C.column d * z.val := by
  let d := radicalElement (lastColumn (C.proj g))
  let z := (C.column d)⁻¹ * g
  have hp := eq_radicalElement_mul_levi (C.proj g)
  have hz : z ∈ C.predecessorSubgroup := by
    refine ⟨⟨C.linearPart g, (RankinSelberg.mem_mirabolic_iff_lastRow _).mpr hg⟩, ?_⟩
    change levi (projection (C.proj g)) = C.proj ((C.column d)⁻¹ * g)
    rw [map_mul, map_inv, C.proj_column]
    exact eq_inv_mul_iff_mul_eq.mpr hp.symm
  exact ⟨d, ⟨z, hz⟩, by simp [z]⟩

end Covers

end Langlands.KazhdanPatterson.MirabolicRank

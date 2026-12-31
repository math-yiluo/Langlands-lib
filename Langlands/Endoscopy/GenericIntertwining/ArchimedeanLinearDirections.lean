import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPositionTransport
import Langlands.Group.GL.InversionRoots
import Mathlib.Data.Fin.Tuple.Sort

/-! # Outward galleries of complete linear flags -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive WeylLift WeylLift.CompactLabel Module Langlands.GeneralLinear

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {n : ℕ}

/-- Type A directions read by permutations, with compact representatives
multiplicative on left ascents by adjacent transpositions. -/
structure LinearDirections (S : ParabolicPair R) (n : ℕ) where
  lift : Equiv.Perm (Fin n) → WeylLift S S
  compact : ∀ p, (lift p).rep ∈ R.maximalCompact
  one : (lift 1).rep = 1
  ascent : ∀ (p : Equiv.Perm (Fin n)) (k l : Fin n), k.val + 1 = l.val → p⁻¹ k < p⁻¹ l →
    (lift (Equiv.swap k l * p)).rep = (lift (Equiv.swap k l)).rep * (lift p).rep
  ray : Fin n → Fin n → Dual ℝ S.splitPart
  cover : ∀ α ∈ S.rootDirections.roots, ∃ i j, i ≠ j ∧ ray i j = α
  positive : ∀ (p : Equiv.Perm (Fin n)) i j, i ≠ j →
    (ray i j ∈ (lift p).positiveDirections ↔ p i < p j)
  trans : ∀ C, S.rootDirections.Chamber C → ∀ i j k,
    ray i j ∈ C → ray j k ∈ C → ray i k ∈ C

namespace LinearDirections

variable (T : LinearDirections S n) {p q : Equiv.Perm (Fin n)}
  {C : Set (Dual ℝ S.splitPart)} {α : Dual ℝ S.splitPart}

def label (p : Equiv.Perm (Fin n)) : CompactLabel S := ⟨S,T.lift p,T.compact p⟩

theorem at_one : T.label 1 = baseLabel S := by
  have he : T.lift 1 = unitLift S := eq_of_rep T.one
  unfold label
  simp only [he]
  rfl

theorem pos_injective : Function.Injective (fun p => (T.lift p).positiveDirections) := by
  intro p q he
  change (T.lift p).positiveDirections = (T.lift q).positiveDirections at he
  have h : StrictMono (q * p⁻¹) := by
    intro i j hij
    have hn := p⁻¹.injective.ne hij.ne
    have hm := (T.positive p _ _ hn).mpr (by simpa using hij)
    rw [he] at hm
    exact (T.positive q _ _ hn).mp hm
  exact ((mul_inv_eq_one.mp (((q * p⁻¹).monotone_iff).mp h.monotone))).symm

private theorem consecutive {i j : Fin n} (hp : p i < p j) (hC : S.rootDirections.Chamber C)
    (he : C = RootArrangement.cross (T.lift p).positiveDirections (T.ray i j)) :
    (p i).val + 1 = (p j).val := by
  have hn : i ≠ j := fun h => hp.ne (congrArg p h)
  by_contra h
  let a : Fin n := ⟨(p i).val + 1,by omega⟩
  obtain ⟨k,hk⟩ := p.surjective a
  have h₁ : p i < p k := by rw [hk]; exact Nat.lt_succ_self _
  have h₂ : p k < p j := by rw [hk]; change (p i).val + 1 < _; omega
  have hik : i ≠ k := fun e => h₁.ne (congrArg p e)
  have hkj : k ≠ j := fun e => h₂.ne (congrArg p e)
  have hi : T.ray i k ≠ T.ray i j := by
    intro e
    have h' := T.positive (p * Equiv.swap i k) i k hik
    rw [e,T.positive _ _ _ hn] at h'
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hn.symm hkj.symm] at h'
    exact h₁.not_gt (h'.mp h₂)
  have hj : T.ray k j ≠ T.ray i j := by
    intro e
    have h' := T.positive (p * Equiv.swap k j) k j hkj
    rw [e,T.positive _ _ _ hn] at h'
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hik hn] at h'
    exact h₂.not_gt (h'.mp h₁)
  have ha := (T.positive p i j hn).mpr hp
  have hc := T.trans C hC i k j
    (he.symm ▸ Set.mem_insert_of_mem _ ⟨(T.positive p _ _ hik).mpr h₁,hi⟩)
    (he.symm ▸ Set.mem_insert_of_mem _ ⟨(T.positive p _ _ hkj).mpr h₂,hj⟩)
  exact (hC.neg_mem ((T.lift p).directions_chamber.subset ha)).mp
    (he.symm ▸ Set.mem_insert _ _) hc

theorem cross_eq (hb : α ∈ (labeling S).pos (baseLabel S)) (ha : α ∈ (T.lift p).positiveDirections)
    (hC : S.rootDirections.Chamber C) (he : C = RootArrangement.cross (T.lift p).positiveDirections α) :
    ∃ k l : Fin n, k.val + 1 = l.val ∧ p⁻¹ k < p⁻¹ l ∧
      C = (T.lift (Equiv.swap k l * p)).positiveDirections := by
  obtain ⟨i,j,hn,rfl⟩ := T.cover α ((T.lift p).directions_chamber.subset ha)
  rw [← T.at_one] at hb
  have hij : i < j := (T.positive 1 i j hn).mp hb
  have hp := (T.positive p i j hn).mp ha
  have hs := T.consecutive hp hC he
  refine ⟨p i,p j,hs,by simpa using hij,hC.eq_of_subset (T.lift _).directions_chamber ?_⟩
  rw [he]
  rintro β (rfl | ⟨hβ,hne⟩)
  · rw [((T.lift _).directions_chamber.neg_mem ((T.lift p).directions_chamber.subset ha)),
      T.positive _ _ _ hn]
    simpa using hp.not_gt
  obtain ⟨k,l,hkl,rfl⟩ := T.cover β ((T.lift p).directions_chamber.subset hβ)
  have hlt := (T.positive p k l hkl).mp hβ
  apply (T.positive _ _ _ hkl).mpr
  by_contra! h
  have hrev : (p k,p l) ∈ permutationInversions n (Equiv.swap (p i) (p j)) := by
    rw [mem_permutationInversions_iff]
    exact ⟨hlt,h.lt_of_ne (fun e => hkl (((Equiv.swap (p i) (p j) * p).injective e).symm))⟩
  rw [permutationInversions_adjacentSwap hs,Finset.mem_singleton,Prod.mk.injEq] at hrev
  exact hne (congrArg₂ T.ray (p.injective hrev.1) (p.injective hrev.2))

theorem exists_lift (j : CompactLabel S) :
    ∃ p, (labeling S).pos j = (T.lift p).positiveDirections := by
  let P (i : CompactLabel S) := ∃ p, (labeling S).pos i = (T.lift p).positiveDirections
  have h : P (baseLabel S) := ⟨1,by rw [← T.at_one]; rfl⟩
  refine outward_induction (fun i k => P i → P k) (fun _ _ hs ⟨p,hp⟩ => ⟨p,hs.symm.trans hp⟩)
    ?_ (fun _ _ _ _ f g => g ∘ f) j h
  rintro X Y α hb ha _ he ⟨p,hp⟩
  rw [hp] at ha he
  obtain ⟨k,l,_,_,e⟩ := T.cross_eq hb ha ((labeling S).chamber _) he
  exact ⟨_,e⟩

variable {g : G} {U : Subgroup G} {χ : U →* ℂˣ} {a : ℝˣ}

/-- On each chamber use its unique permutation, translated by the base long element. -/
def representatives (g : G) (C : Set (Dual ℝ S.splitPart)) : G :=
  g * (T.lift (Function.invFun (fun p => (T.lift p).positiveDirections) C)).rep

theorem representatives_apply (g : G) (p : Equiv.Perm (Fin n)) :
    T.representatives g ((labeling S).pos (T.label p)) = g * (T.lift p).rep := by
  change T.representatives g (T.lift p).positiveDirections = _
  unfold representatives
  rw [Function.leftInverse_invFun T.pos_injective p]

theorem longAt_label (g : G) (p : Equiv.Perm (Fin n)) :
    longAt (T.representatives g) (T.label p) = g := by
  rw [longAt,T.representatives_apply]
  exact mul_inv_cancel_right _ _

theorem positions (h : GenericPosition S.oppositePair χ g)
    (pin : ∀ k l : Fin n, k.val + 1 = l.val → RootPosition R χ a (T.lift (Equiv.swap k l)) g g) :
    ChamberPositions S χ a (T.representatives g) where
  base := by
    rw [← T.at_one, T.representatives_apply, T.one, mul_one]
    exact h
  steps X Y α hb ha _ he := by
    obtain ⟨p,hp⟩ := T.exists_lift (chamber X)
    rw [hp] at ha he
    obtain ⟨k,l,hkl,hasc,hq⟩ := T.cross_eq hb ha ((labeling S).chamber _) he
    refine ⟨T.label p,T.label (Equiv.swap k l * p),hp,hq,?_⟩
    rw [T.longAt_label,T.longAt_label]
    have e : (T.lift p).ratio (T.lift (Equiv.swap k l * p)) = T.lift (Equiv.swap k l) := by
      apply eq_of_rep
      change (T.lift (Equiv.swap k l * p)).rep * (T.lift p).rep⁻¹ = _
      rw [T.ascent p k l hkl hasc, mul_inv_cancel_right]
    change RootPosition R χ a ((T.lift p).ratio (T.lift (Equiv.swap k l * p))) g g
    rw [e]
    exact pin k l hkl

end LinearDirections
end Langlands.Endoscopy.GenericIntertwining.SmoothModel

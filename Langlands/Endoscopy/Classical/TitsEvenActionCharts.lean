import Langlands.Endoscopy.Classical.TitsEvenActionBlocks

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even.Chart

open EvenOrthogonal (Cuts Index StandardFlag Space)
open EvenOrthogonal.MatrixModel (coord points standardParabolic)
open EvenOrthogonal.MatrixModel.Comparison (coordEquiv coord_injective specialEquiv rep)
open SplitBC.LeviBlocks
open Tempered Tempered.EvenSignedLift
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

variable {m : ℕ} {K : Type u} [Field K] {d : Kˣ} (c : Cuts m)

def place (m l : ℕ) (i : Index (m-l)) : J (m+1) :=
  coord m (Sum.map (Option.map (fun j : Fin (m-l) => (⟨l+j.val, by omega⟩ : Fin m)))
    (Option.map (fun j : Fin (m-l) => (⟨l+j.val, by omega⟩ : Fin m))) i)

theorem place_val {l : ℕ} (hl : l ≤ m) (i : Index (m-l)) :
    (place m l i).val = l + (coord (m-l) i).val := by
  rcases i with (_|i)|(_|i) <;> simp [place, coord, EvenOrthogonal.position] <;> omega

def center (i : Index (m-c.last)) : J (m+1-c.widen.last) :=
  ⟨(coord (m-c.last) i).val, by
    have h := (coord (m-c.last) i).isLt
    have := SplitBC.last_le c
    simp only [SplitBC.size, Cuts.last_widen] at *
    omega⟩

theorem center_injective : Function.Injective (center c) := by
  intro i j h
  have he := congrArg Fin.val h
  exact coord_injective _ (Fin.ext he)

def label : All c → SplitBC.LeviBlocks.Coord .sp c.widen
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (.inr i)
  | .inr i => .inr (.inl (center c i))

theorem coord_order (i : All c) :
    coord m (order c i) = cellPos c.widen (label c i) := by
  rcases i with (i|i)|i
  · rfl
  · apply Fin.ext
    change 2 * m + 1 - (c.start i.1 + i.2.val) = (SplitBC.blockPos .sp c.widen i.1 i.2).rev.val
    rw [Fin.val_rev]
    change _ = 2 * (m+1) - (c.start i.1 + i.2.val + 1)
    omega
  · exact Fin.ext (place_val (SplitBC.last_le c) i)

theorem matrix_one (d : Kˣ) (m : ℕ) : EvenOrthogonal.matrix (1 : EvenOrthogonal.full m d) = 1 := by
  change LinearMap.toMatrix' (LinearMap.id : Module.End K (Space m K)) = 1
  simp

theorem gl_entry (x : c.Blocks K) (i j : All c) :
    (glPart c.widen x).val (coord m (order c i)) (coord m (order c j)) =
      Matrix.fromBlocks (diag x) 0 0 (1 : Matrix (Index (m-c.last)) (Index (m-c.last)) K) i j := by
  rw [coord_order, coord_order]
  unfold glPart
  erw [leviHom_apply c.widen x]
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> try rfl
  change (1 : Matrix (J (m+1-c.widen.last)) _ K) (center c i) (center c j) =
    (1 : Matrix (Index (m-c.last)) _ K) i j
  simp [Matrix.one_apply, (center_injective c).eq_iff]

theorem joined_entry (M : Matrix (Pair c) (Pair c) K) (h : EvenOrthogonal.full (m-c.last) d)
    (i j : All c) : LinearMap.toMatrix' (joined c M h) (order c i) (order c j) =
      Matrix.fromBlocks M 0 0 (EvenOrthogonal.matrix h) i j := by
  have he := congrArg (fun X : Matrix (All c) (All c) K => X i j)
    (LinearMap.toMatrix_toLin (EvenSignedLift.frame c K) (EvenSignedLift.frame c K)
      (Matrix.fromBlocks M 0 0 (EvenOrthogonal.matrix h)))
  rw [LinearMap.toMatrix_apply, frame_apply] at he
  rw [LinearMap.toMatrix'_apply]
  exact (congrFun (frame_repr c (joined c M h (Pi.single (order c j) 1))) i).symm.trans he

variable {c}

def AtTail (m l : ℕ) (h : EvenOrthogonal.special (m-l) d)
    (X : Matrix (J (m+1)) (J (m+1)) K) : Prop :=
  (∀ i j, X (place m l i) (place m l j) = (EvenOrthogonal.matrix h.val - 1) i j) ∧
    ∀ i j, X i j ≠ 0 → ∃ u v, i = place m l u ∧ j = place m l v

theorem tail_unique {l l' : ℕ} (e : l = l') {h : EvenOrthogonal.special (m-l) d}
    {X Y : Matrix (J (m+1)) (J (m+1)) K} (hx : AtTail m l h X)
    (hy : AtTail m l' (cast (congrArg (fun j => ↥(EvenOrthogonal.special (m-j) d)) e) h) Y) :
    X = Y := by
  subst l'
  ext i j
  by_cases hz : X i j = 0 ∧ Y i j = 0
  · exact hz.1.trans hz.2.symm
  have ht : ∃ u v, i = place m l u ∧ j = place m l v := by
    by_cases hi : X i j = 0
    · exact hy.2 i j (fun hj => hz ⟨hi,hj⟩)
    · exact hx.2 i j hi
  obtain ⟨u,v,rfl,rfl⟩ := ht
  exact (hx.1 _ _).trans (hy.1 _ _).symm

theorem place_fixed {l : ℕ} (hl : l ≤ m) {a : Signed (m+1)}
    (ha : ∀ x : Fin (m+1), l ≤ x.val → a.perm x = x ∧ a.flip x = false)
    (i : Index (m-l)) : Q a (place m l i) = place m l i ∧
      coeff .even K a (place m l i) = (-1 : K) ^ a.flips.card := by
  have hx : l ≤ (place m l i).val := by rw [place_val hl]; omega
  have hy : l ≤ (place m l i).rev.val := by
    rw [Fin.val_rev, place_val hl]
    have hi := (coord (m-l) i).isLt
    simp only [SplitBC.size] at *
    omega
  refine ⟨?_, BC.coeff_fixed_tail .even K ha _ hx hy⟩
  suffices ∀ j : I (m+1), l ≤ j.val → l ≤ j.rev.val → row .even a j = j from this _ hx hy
  clear hx hy
  intro j hx hy
  unfold row
  split
  · rename_i h
    obtain ⟨hp,hf⟩ := ha ⟨_, h⟩ hx
    dsimp only
    rw [hp,hf]; rfl
  split
  · rename_i h
    obtain ⟨hp,hf⟩ := ha ⟨_, h⟩ hy
    dsimp only
    rw [hp,hf]
    exact Fin.rev_rev _
  · rfl

theorem AtTail.comm [CharZero K] {l : ℕ} (hl : l ≤ m) {a : Signed (m+1)}
    (ha : ∀ x : Fin (m+1), l ≤ x.val → a.perm x = x ∧ a.flip x = false)
    {h : EvenOrthogonal.special (m-l) d} {X : Matrix (J (m+1)) (J (m+1)) K}
    (hx : AtTail m l h X) : (N K a).val * X = X * (N K a).val := by
  ext i j
  obtain ⟨i,rfl⟩ := (Q a).surjective i
  simp only [Matrix.mul_apply, N_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    (Q a).injective.eq_iff, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hp := place_fixed (K := K) hl ha
  by_cases hz : X i j = 0
  · have hz' : X (Q a i) (Q a j) = 0 := by
      by_contra hn
      obtain ⟨u,v,hu,hv⟩ := hx.2 _ _ hn
      have hi := (Q a).injective (hu.trans (hp u).1.symm)
      have hj := (Q a).injective (hv.trans (hp v).1.symm)
      rw [hi,hj,(hp u).1,(hp v).1,←hi,←hj] at hn
      exact hn hz
    rw [hz, hz', zero_mul, mul_zero]
  obtain ⟨u,v,rfl,rfl⟩ := hx.2 _ _ hz
  rw [(hp u).1, (hp v).1, (hp u).2, (hp v).2, mul_comm]

open EvenOrthogonal (component)

theorem component_joined (c : Cuts m) (d : Kˣ) (z : ZMod 2) :
    (component m d (sgn z)).val.toLinearMap = joined c 1 (component (m-c.last) d (sgn z)) := by
  apply LinearMap.ext
  intro x
  apply (order c).surjective.injective_comp_right
  dsimp only
  rw [joined_coords, Matrix.one_mulVec]
  funext i
  rcases i with (i|i)|((_ | i)|(_ | i)) <;>
    by_cases hz : sgn z = 1 <;>
    simp [component, hz, EvenOrthogonal.epsilon, EvenOrthogonal.reflect, order, EvenSignedLift.axis, Cuts.shift]

def widen {c c' : Cuts m} (B : BlockMap c c') : BlockMap c.widen c'.widen :=
  ⟨B.perm, B.size, B.sign⟩

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {d₀ : F.Carrierˣ} {s : StandardFlag m d₀}
  {e : (s.cuts.Blocks F.Carrier × points (m - s.cuts.last) d₀) ≃ₜ* (standardParabolic F s).M}

attribute [local instance] SplitBC.padic_charZero

theorem block_entry (he : IsEvenBlockChart F s e) (x : s.cuts.Blocks F.Carrier)
    (h : EvenOrthogonal.special (m-s.cuts.last) d₀) (i j : All s.cuts) :
    (e (x, specialEquiv _ d₀ h)).val.val.val (coord m (order s.cuts i)) (coord m (order s.cuts j)) =
      Matrix.fromBlocks (diag x) 0 0 (EvenOrthogonal.matrix h.val) i j := by
  rw [← pull_entry, EvenOrthogonal.matrix, pull_block F s e he, joined_entry]

theorem atTail (he : IsEvenBlockChart F s e) (x : s.cuts.Blocks F.Carrier)
    (h : EvenOrthogonal.special (m-s.cuts.last) d₀) :
    AtTail m s.cuts.last h ((e (x,specialEquiv _ d₀ h)).val.val.val - (glPart s.cuts.widen x).val) := by
  have H (i j : All s.cuts) :
      ((e (x,specialEquiv _ d₀ h)).val.val.val - (glPart s.cuts.widen x).val)
        (coord m (order s.cuts i)) (coord m (order s.cuts j)) =
        Matrix.fromBlocks (0 : Matrix (Pair s.cuts) (Pair s.cuts) F.Carrier) 0 0
          (EvenOrthogonal.matrix h.val - 1) i j := by
    rw [Matrix.sub_apply, block_entry F he, gl_entry]
    cases i <;> cases j <;> simp
  refine ⟨fun i j => H (.inr i) (.inr j), ?_⟩
  intro i j
  obtain ⟨i,rfl⟩ := ((order s.cuts).trans (coordEquiv m)).surjective i
  obtain ⟨j,rfl⟩ := ((order s.cuts).trans (coordEquiv m)).surjective j
  rw [Equiv.trans_apply, Equiv.trans_apply, EvenOrthogonal.MatrixModel.Comparison.coordEquiv_apply,
    EvenOrthogonal.MatrixModel.Comparison.coordEquiv_apply, H]
  cases i <;> cases j <;> try exact fun h => (h rfl).elim
  exact fun _ => ⟨_,_,rfl,rfl⟩


theorem rep_pull (x : points m d₀) : rep m d₀ (pull m d₀ x) = x.val := by
  change rep m d₀ ((specialEquiv m d₀).symm x).val = _
  rw [← EvenOrthogonal.MatrixModel.Comparison.specialEquiv_apply, MulEquiv.apply_symm_apply]

theorem E_intertwine (he : IsEvenBlockChart F s e) (z : ZMod 2) (x : s.cuts.Blocks F.Carrier)
    (h : EvenOrthogonal.special (m-s.cuts.last) d₀) :
    E m d₀ z * (e (x,specialEquiv _ d₀ h)).val.val =
      (e (x,specialEquiv _ d₀ (evenResidualAction z h))).val.val * E m d₀ z := by
  let k := component m d₀ (sgn z)
  let l := component (m-s.cuts.last) d₀ (sgn z)
  have hmul : l * h.val = (evenResidualAction z h).val * l := by
    change _ = l * h.val * l⁻¹ * l
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hfull : k * pull m d₀ (e (x,specialEquiv _ d₀ h)).val =
      pull m d₀ (e (x,specialEquiv _ d₀ (evenResidualAction z h))).val * k := by
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    change k.val.toLinearMap.comp (pull m d₀ _).val.toLinearMap =
      (pull m d₀ _).val.toLinearMap.comp k.val.toLinearMap
    unfold k
    rw [component_joined s.cuts, pull_block F s e he, pull_block F s e he,
      joined_mul, joined_mul, one_mul, mul_one, hmul]
  have H := congrArg (rep m d₀) hfull
  rw [map_mul, map_mul, rep_pull, rep_pull] at H
  exact H

variable {t : StandardFlag m d₀}
  {f : (t.cuts.Blocks F.Carrier × points (m - t.cuts.last) d₀) ≃ₜ* (standardParabolic F t).M}

theorem block_conj (he : IsEvenBlockChart F s e) (hf : IsEvenBlockChart F t f)
    {B : BlockMap s.cuts t.cuts} {a : Signed (m+1)} (ha : BC.Corresponds (widen B) a)
    (z : ZMod 2) (hl : s.cuts.last = t.cuts.last) :
    BlockConjugates F e f B z hl (E m d₀ z * N F.Carrier a) := by
  intro x h
  let y := act B x
  let h' := cast (congrArg (fun j => ↥(EvenOrthogonal.special (m-j) d₀)) hl) h
  have hc : cast (congrArg (fun j => ↥(EvenOrthogonal.special (m-j) d₀)) hl)
      (evenResidualAction z h) = evenResidualAction z h' := by
    suffices ∀ (r : ℕ) (h₀ : s.cuts.last = r),
      cast (congrArg (fun j => ↥(EvenOrthogonal.special (m-j) d₀)) h₀) (evenResidualAction z h) =
        evenResidualAction z (cast (congrArg (fun j => ↥(EvenOrthogonal.special (m-j) d₀)) h₀) h)
      from this _ hl
    intro r hr; subst r; rfl
  have ht := atTail F he x h
  have hu := atTail F hf y h'
  have hh := ht.comm (SplitBC.last_le s.cuts) ha.2.2
  have heq := tail_unique hl ht hu
  let X := (e (x,specialEquiv _ d₀ h)).val.val
  let Y := (f (y,specialEquiv _ d₀ h')).val.val
  have hN : N F.Carrier a * X = Y * N F.Carrier a := by
    apply Units.ext
    have hm := congrArg Units.val (gl_intertwine F ha x)
    change (N F.Carrier a).val * (glPart s.cuts.widen x).val =
      (glPart t.cuts.widen y).val * (N F.Carrier a).val at hm
    conv_rhs at hh => rw [heq]
    rw [Matrix.mul_sub, Matrix.sub_mul, hm, sub_left_inj] at hh
    exact hh
  rw [hc, mul_inv_eq_iff_eq_mul]
  change E m d₀ z * N F.Carrier a * X = (f (y,specialEquiv _ d₀ (evenResidualAction z h'))).val.val * _
  rw [mul_assoc, hN, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * N F.Carrier a) (E_intertwine F hf z y h')

end Langlands.Endoscopy.ClassicalTits.Even.Chart

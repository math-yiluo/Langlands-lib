import Langlands.Representation.Archimedean.GLMatrixUnitFamily
import Langlands.Representation.Archimedean.WeightMajorizationSquare

/-!
# The action of `𝔤𝔩_n` on forms evaluated on matrix units

Functions `g : (Fin r → Fin n × Fin n) → V` of `r` index pairs model `V`-valued `r`-forms
evaluated on the matrix units `E_{ab}` of `𝔤𝔩_n`. This file defines the coadjoint action
`slotOp` of `E_{ij}` on one argument, its sum `tupleOp` over all arguments, and the action
`formOp e i j = e_{ij} + tupleOp i j` of `𝔤𝔩_n` on such functions. The `formOp e i j` satisfy
the `𝔤𝔩_n` relations when the `e_{ij}` do (`isGLFamily_formOp`), and `mem_wt_formOp_iff` describes
their weights. Each `formOp e i j` preserves alternation (`IsAltForm.formOp`). It preserves
block support for `A` when `i` and `j` lie in the same block (`IsBlockSupported.formOp`).
For the inner product `formInner g h = ∑_y ⟪g y, h y⟫`, `formOp e j i` is adjoint to
`formOp e i j` when `e` is unitary (`formInner_formOp`).
-/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function

/-! ## Families satisfying the `𝔤𝔩_n` relations -/

section Families

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem IsGLFamily.add {a b : Fin n → Fin n → Module.End ℂ V} (ha : IsGLFamily a)
    (hb : IsGLFamily b) (hab : ∀ i j k l, Commute (a i j) (b k l)) :
    IsGLFamily (fun i j => a i j + b i j) := by
  intro i j k l
  have e1 : (if j = k then a i l + b i l else 0) =
      (if j = k then a i l else 0) + (if j = k then b i l else 0) := by
    split_ifs <;> simp
  have e2 : (if l = i then a k j + b k j else 0) =
      (if l = i then a k j else 0) + (if l = i then b k j else 0) := by
    split_ifs <;> simp
  rw [e1, e2, add_mul, mul_add, mul_add, ha i j k l, hb i j k l, (hab i j k l).eq,
    ← (hab k l i j).eq]
  simp only [mul_add, add_mul]
  abel

theorem IsGLFamily.sum {ι : Type*} (s : Finset ι) {a : ι → Fin n → Fin n → Module.End ℂ V}
    (ha : ∀ m ∈ s, IsGLFamily (a m))
    (hc : ∀ m ∈ s, ∀ m' ∈ s, m ≠ m' → ∀ i j k l, Commute (a m i j) (a m' k l)) :
    IsGLFamily (fun i j => ∑ m ∈ s, a m i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro i j k l
    simp
  | insert m s hm ih =>
    have ih' := ih (fun m' hm' => ha m' (mem_insert_of_mem hm'))
      (fun m₁ h₁ m₂ h₂ h => hc m₁ (mem_insert_of_mem h₁) m₂ (mem_insert_of_mem h₂) h)
    simp only [sum_insert hm]
    refine (ha m (mem_insert_self m s)).add ih' fun i j k l => Commute.sum_right _ _ _ ?_
    intro m' hm'
    exact hc m (mem_insert_self m s) m' (mem_insert_of_mem hm')
      (fun h => hm (h ▸ hm')) i j k l

end Families

/-! ## The coadjoint action on functions of index pairs -/

section Slot

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The action of the matrix unit `E_{ij}` on a function `φ` of index pairs, viewed as the
values `φ(a, b) = φ(E_{ab})` of a linear form on `𝔤𝔩_n`: `(E_{ij} · φ)(E_{ab}) =
-φ([E_{ij}, E_{ab}]) = δ_{bi} φ(E_{aj}) - δ_{aj} φ(E_{ib})`. -/
def slotOp (i j : Fin n) (φ : Fin n × Fin n → X) (β : Fin n × Fin n) : X :=
  (if β.2 = i then φ (β.1, j) else 0) - if β.1 = j then φ (i, β.2) else 0

theorem slotOp_gl (i j k l : Fin n) (φ : Fin n × Fin n → X) (β : Fin n × Fin n) :
    slotOp i j (slotOp k l φ) β = slotOp k l (slotOp i j φ) β +
      ((if j = k then slotOp i l φ β else 0) - if l = i then slotOp k j φ β else 0) := by
  obtain ⟨a, b⟩ := β
  simp only [slotOp]
  split_ifs <;> subst_vars <;> simp_all

/-- Two slot actions in different variables commute. -/
theorem slotOp_slotOp_comm (i j k l : Fin n) (Φ : Fin n × Fin n → Fin n × Fin n → X)
    (β β' : Fin n × Fin n) :
    slotOp i j (fun α => slotOp k l (Φ α) β') β =
      slotOp k l (fun α' => slotOp i j (fun α => Φ α α') β) β' := by
  simp only [slotOp]
  split_ifs <;> abel

theorem slotOp_map {Y : Type*} [AddCommGroup Y] (f : X →+ Y) (i j : Fin n)
    (φ : Fin n × Fin n → X) (β : Fin n × Fin n) :
    slotOp i j (fun α => f (φ α)) β = f (slotOp i j φ β) := by
  simp only [slotOp]
  split_ifs <;> simp

theorem slotOp_add (i j : Fin n) (φ ψ : Fin n × Fin n → X) (β : Fin n × Fin n) :
    slotOp i j (φ + ψ) β = slotOp i j φ β + slotOp i j ψ β := by
  simp only [slotOp, Pi.add_apply]
  split_ifs <;> abel

theorem slotOp_zero (i j : Fin n) (β : Fin n × Fin n) : slotOp i j (0 : Fin n × Fin n → X) β = 0 := by
  simp only [slotOp, Pi.zero_apply]
  split_ifs <;> simp

end Slot

section SlotModule

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem slotOp_smul (c : ℂ) (i j : Fin n) (φ : Fin n × Fin n → V) (β : Fin n × Fin n) :
    slotOp i j (c • φ) β = c • slotOp i j φ β := by
  simp only [slotOp, Pi.smul_apply, smul_sub]
  split_ifs <;> simp

end SlotModule

/-! ## Operators on forms -/

section Tuple

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The action of `E_{ij}` on the `m`-th argument of a function of `r` index pairs. -/
def slotTupleOp (m : Fin r) (i j : Fin n) : Module.End ℂ ((Fin r → Fin n × Fin n) → V) where
  toFun g y := slotOp i j (fun α => g (update y m α)) (y m)
  map_add' g h := by
    funext y
    exact slotOp_add i j (fun α => g (update y m α)) (fun α => h (update y m α)) (y m)
  map_smul' c g := by
    funext y
    exact slotOp_smul c i j (fun α => g (update y m α)) (y m)

theorem slotTupleOp_apply (m : Fin r) (i j : Fin n) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) :
    slotTupleOp m i j g y = slotOp i j (fun α => g (update y m α)) (y m) := rfl

theorem slotTupleOp_mul_apply (m : Fin r) (i j k l : Fin n) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) :
    ((slotTupleOp m i j * slotTupleOp m k l : Module.End ℂ ((Fin r → Fin n × Fin n) → V)) g) y =
      slotOp i j (slotOp k l (fun α => g (update y m α))) (y m) := by
  simp only [Module.End.mul_apply, slotTupleOp_apply, update_idem, update_self]

theorem isGLFamily_slotTupleOp (m : Fin r) :
    IsGLFamily (fun i j => (slotTupleOp m i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V))) := by
  intro i j k l
  refine LinearMap.ext fun g => funext fun y => ?_
  rw [slotTupleOp_mul_apply, slotOp_gl, LinearMap.add_apply, Pi.add_apply,
    slotTupleOp_mul_apply, LinearMap.sub_apply, Pi.sub_apply]
  congr 2
  · split_ifs <;> rfl
  · split_ifs <;> rfl

theorem commute_slotTupleOp {m m' : Fin r} (h : m ≠ m') (i j k l : Fin n) :
    Commute (slotTupleOp m i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V))
      (slotTupleOp m' k l) := by
  refine LinearMap.ext fun g => funext fun y => ?_
  simp only [Module.End.mul_apply, slotTupleOp_apply, update_of_ne h.symm, update_of_ne h]
  rw [slotOp_slotOp_comm]
  congr 1
  funext α'
  congr 1
  funext α
  rw [update_comm h]

/-- The action `θ_{ij} = ∑_m θ^m_{ij}` of `E_{ij}` on all arguments. -/
def tupleOp (i j : Fin n) : Module.End ℂ ((Fin r → Fin n × Fin n) → V) :=
  ∑ m, slotTupleOp m i j

theorem tupleOp_apply (i j : Fin n) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) :
    tupleOp i j g y = ∑ m, slotOp i j (fun α => g (update y m α)) (y m) := by
  simp only [tupleOp, LinearMap.coe_sum, Finset.sum_apply]
  rfl

theorem isGLFamily_tupleOp :
    IsGLFamily (fun i j => (tupleOp i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V))) :=
  IsGLFamily.sum univ (fun m _ => isGLFamily_slotTupleOp m)
    (fun _ _ _ _ h i j k l => commute_slotTupleOp h i j k l)

/-- The diagonal operators act on the arguments by minus the tuple weight. -/
theorem tupleOp_self_apply (k : Fin n) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) : tupleOp k k g y = -((tupleWeight y k : ℤ) : ℂ) • g y := by
  have hm : ∀ m, slotOp k k (fun α => g (update y m α)) (y m) =
      ((if (y m).2 = k then 1 else 0) - (if (y m).1 = k then 1 else 0) : ℂ) • g y := by
    intro m
    simp only [slotOp, sub_smul, ite_smul, one_smul, zero_smul]
    congr 1
    · split_ifs with h
      · rw [show ((y m).1, k) = y m from Prod.ext rfl h.symm, update_eq_self]
      · rfl
    · split_ifs with h
      · rw [show (k, (y m).2) = y m from Prod.ext h.symm rfl, update_eq_self]
      · rfl
  rw [tupleOp_apply]
  simp only [hm, ← sum_smul, sum_sub_distrib, sum_boole, tupleWeight]
  push_cast
  rw [neg_sub]

/-- The action of `𝔤𝔩_n` on `F`-valued functions of `r` index pairs: `Δ_{ij} = e_{ij} + θ_{ij}`,
the action on `F ⊗ ((𝔤𝔩_n)^*)^{⊗ r}` in the coordinates given by the matrix units. -/
def formOp (e : Fin n → Fin n → Module.End ℂ V) (i j : Fin n) :
    Module.End ℂ ((Fin r → Fin n × Fin n) → V) :=
  (e i j).compLeft (Fin r → Fin n × Fin n) + tupleOp i j

theorem formOp_apply (e : Fin n → Fin n → Module.End ℂ V) (i j : Fin n)
    (g : (Fin r → Fin n × Fin n) → V) (y : Fin r → Fin n × Fin n) :
    formOp e i j g y = e i j (g y) + ∑ m, slotOp i j (fun α => g (update y m α)) (y m) := by
  rw [formOp, LinearMap.add_apply, Pi.add_apply, tupleOp_apply]
  rfl

theorem commute_compLeft_tupleOp (f : Module.End ℂ V) (i j : Fin n) :
    Commute (f.compLeft (Fin r → Fin n × Fin n)) (tupleOp i j) := by
  refine LinearMap.ext fun g => funext fun y => ?_
  simp only [Module.End.mul_apply]
  show f (tupleOp i j g y) = tupleOp i j (f.compLeft (Fin r → Fin n × Fin n) g) y
  rw [tupleOp_apply, tupleOp_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (slotOp_map f.toAddMonoidHom i j (fun α => g (update y m α)) (y m)).symm

theorem isGLFamily_formOp {e : Fin n → Fin n → Module.End ℂ V} (he : IsGLFamily e) :
    IsGLFamily (fun i j => (formOp e i j : Module.End ℂ ((Fin r → Fin n × Fin n) → V))) := by
  refine IsGLFamily.add (a := fun i j => (e i j).compLeft (Fin r → Fin n × Fin n))
    (b := fun i j => tupleOp i j) ?_ isGLFamily_tupleOp
    fun i j k l => commute_compLeft_tupleOp _ _ _
  intro i j k l
  refine LinearMap.ext fun g => funext fun y => ?_
  have h := congrArg (fun T : Module.End ℂ V => T (g y)) (he i j k l)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply] at h
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply,
    Pi.sub_apply]
  rw [show ((e i j).compLeft (Fin r → Fin n × Fin n)) (((e k l).compLeft _) g) y =
    e i j (e k l (g y)) from rfl, h]
  congr 1
  congr 1
  · split_ifs <;> rfl
  · split_ifs <;> rfl

theorem formOp_self_apply (e : Fin n → Fin n → Module.End ℂ V) (k : Fin n)
    (g : (Fin r → Fin n × Fin n) → V) (y : Fin r → Fin n × Fin n) :
    formOp e k k g y = e k k (g y) - ((tupleWeight y k : ℤ) : ℂ) • g y := by
  rw [formOp, LinearMap.add_apply, Pi.add_apply, tupleOp_self_apply, neg_smul, ← sub_eq_add_neg]
  rfl

/-- A function of `r` index pairs is a weight vector of weight `μ` for `Δ` exactly when each
value `g y` has weight `μ + ⟨y⟩`. -/
theorem mem_wt_formOp_iff {e : Fin n → Fin n → Module.End ℂ V} {μ : Fin n → ℤ}
    {g : (Fin r → Fin n × Fin n) → V} :
    g ∈ wt (formOp e) μ ↔ ∀ y, g y ∈ wt e (μ + tupleWeight y) := by
  simp only [mem_wt]
  constructor
  · intro h y k
    have := congrFun (h k) y
    rw [formOp_self_apply, Pi.smul_apply, sub_eq_iff_eq_add] at this
    rw [this, Pi.add_apply]
    push_cast
    rw [add_smul]
  · intro h k
    funext y
    rw [formOp_self_apply, h y k, Pi.smul_apply, Pi.add_apply]
    push_cast
    rw [add_smul, add_sub_cancel_right]

end Tuple

/-! ## Alternating and block-supported forms -/

section Forms

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `g` is alternating in its `r` arguments. -/
def IsAltForm (g : (Fin r → Fin n × Fin n) → V) : Prop :=
  ∀ (π : Equiv.Perm (Fin r)) (y : Fin r → Fin n × Fin n),
    g (y ∘ π) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) • g y

/-- `g` vanishes unless every argument is an index pair `(a, b)` with `a ∈ A`, `b ∉ A`. -/
def IsBlockSupported (A : Finset (Fin n)) (g : (Fin r → Fin n × Fin n) → V) : Prop :=
  ∀ (y : Fin r → Fin n × Fin n) (m : Fin r), ¬((y m).1 ∈ A ∧ (y m).2 ∉ A) → g y = 0

theorem IsAltForm.formOp {e : Fin n → Fin n → Module.End ℂ V} {g : (Fin r → Fin n × Fin n) → V}
    (hg : IsAltForm g) (i j : Fin n) : IsAltForm (formOp e i j g) := by
  intro π y
  rw [formOp_apply, formOp_apply, hg π y, map_zsmul, smul_add, Finset.smul_sum]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp π _)
  refine sum_congr rfl fun m _ => ?_
  have hu : ∀ α, g (update (y ∘ π) m α) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) • g (update y (π m) α) := by
    intro α
    rw [← hg π, ← update_comp_eq_of_injective y π.injective m α]
  simp only [Function.comp_apply, hu]
  exact (slotOp_map (zsmulAddGroupHom (α := V) _) i j _ _)

theorem IsBlockSupported.formOp {A : Finset (Fin n)} {e : Fin n → Fin n → Module.End ℂ V}
    {g : (Fin r → Fin n × Fin n) → V} (hg : IsBlockSupported A g) {i j : Fin n}
    (hij : SameBlock A i j) : IsBlockSupported A (formOp e i j g) := by
  intro y m₀ hm₀
  rw [formOp_apply, hg y m₀ hm₀, map_zero, zero_add]
  refine sum_eq_zero fun m _ => ?_
  by_cases hm : m = m₀
  · subst hm
    simp only [slotOp]
    have h1 : (if (y m).2 = i then g (update y m ((y m).1, j)) else 0) = 0 := by
      split_ifs with h
      · refine hg _ m ?_
        rw [update_self]
        intro hP
        exact hm₀ ⟨hP.1, fun hb => hP.2 ((h ▸ hij : SameBlock A (y m).2 j).mp hb)⟩
      · rfl
    have h2 : (if (y m).1 = j then g (update y m (i, (y m).2)) else 0) = 0 := by
      split_ifs with h
      · refine hg _ m ?_
        rw [update_self]
        intro hP
        exact hm₀ ⟨(h ▸ hij : SameBlock A i (y m).1).mp hP.1, hP.2⟩
      · rfl
    rw [h1, h2, sub_zero]
  · have : (fun α => g (update y m α)) = 0 := by
      funext α
      refine hg _ m₀ ?_
      rwa [update_of_ne (Ne.symm hm)]
    rw [this, slotOp_zero]

end Forms

/-! ## Sums over one argument -/

section SumUpdate

variable {X M : Type*} [Fintype X] [AddCommMonoid M]

/-- Two functions of `r`-tuples have the same sum if their sums agree along every line on which
only the `m`-th entry varies. -/
theorem sum_eq_sum_of_sum_update {r : ℕ} (m : Fin r) (K₁ K₂ : (Fin r → X) → M)
    (h : ∀ y, ∑ β, K₁ (update y m β) = ∑ β, K₂ (update y m β)) :
    ∑ y, K₁ y = ∑ y, K₂ y := by
  cases r with
  | zero => exact m.elim0
  | succ r =>
    rw [← (Fin.insertNthEquiv (fun _ => X) m).sum_comp,
      ← (Fin.insertNthEquiv (fun _ => X) m).sum_comp,
      Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun z _ => ?_
    rcases isEmpty_or_nonempty X with hX | ⟨⟨β₀⟩⟩
    · simp [univ_eq_empty]
    · have := h (Fin.insertNth m β₀ z)
      simp only [Fin.update_insertNth] at this
      exact this

end SumUpdate

section SumPairs

variable {n : ℕ} {M : Type*} [AddCommMonoid M]

theorem sum_ite_snd_eq (j : Fin n) (F : Fin n × Fin n → M) :
    ∑ β : Fin n × Fin n, (if β.2 = j then F β else 0) = ∑ a, F (a, j) := by
  rw [Fintype.sum_prod_type]
  simp

theorem sum_ite_fst_eq (i : Fin n) (F : Fin n × Fin n → M) :
    ∑ β : Fin n × Fin n, (if β.1 = i then F β else 0) = ∑ b, F (i, b) := by
  rw [Fintype.sum_prod_type_right]
  simp

end SumPairs

/-! ## The inner product of forms -/

section Inner

variable {n r : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem inner_ite_left (p : Prop) [Decidable p] (x w : V) :
    ⟪if p then x else 0, w⟫_ℂ = if p then ⟪x, w⟫_ℂ else 0 := by
  split_ifs <;> simp

theorem inner_ite_right (p : Prop) [Decidable p] (x w : V) :
    ⟪w, if p then x else 0⟫_ℂ = if p then ⟪w, x⟫_ℂ else 0 := by
  split_ifs <;> simp

/-- The adjoint of the action of `E_{ji}` on one argument is the action of `E_{ij}`. -/
theorem sum_inner_slotOp (i j : Fin n) (φ ψ : Fin n × Fin n → V) :
    ∑ β, ⟪slotOp j i φ β, ψ β⟫_ℂ = ∑ β, ⟪φ β, slotOp i j ψ β⟫_ℂ := by
  simp only [slotOp, inner_sub_left, inner_sub_right, inner_ite_left, inner_ite_right,
    sum_sub_distrib, sum_ite_snd_eq, sum_ite_fst_eq]

/-- The inner product `∑_y ⟪g y, h y⟫` of two `V`-valued functions of `r` index pairs. -/
def formInner (g h : (Fin r → Fin n × Fin n) → V) : ℂ := ∑ y, ⟪g y, h y⟫_ℂ

theorem formInner_tupleOp (i j : Fin n) (g h : (Fin r → Fin n × Fin n) → V) :
    formInner (tupleOp j i g) h = formInner g (tupleOp i j h) := by
  simp only [formInner, tupleOp_apply, sum_inner, inner_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  refine sum_eq_sum_of_sum_update m _ _ fun y => ?_
  simp only [update_idem, update_self]
  exact sum_inner_slotOp i j _ _

theorem compLeft_apply_apply (f : Module.End ℂ V) (g : (Fin r → Fin n × Fin n) → V)
    (y : Fin r → Fin n × Fin n) : f.compLeft (Fin r → Fin n × Fin n) g y = f (g y) := rfl

/-- For a unitary family, the adjoint of `Δ_{ji}` for `formInner` is `Δ_{ij}`. -/
theorem formInner_formOp {e : Fin n → Fin n → Module.End ℂ V} (hu : IsUnitaryFamily e)
    (i j : Fin n) (g h : (Fin r → Fin n × Fin n) → V) :
    formInner (formOp e j i g) h = formInner g (formOp e i j h) := by
  have h1 := formInner_tupleOp i j g h
  simp only [formInner] at h1 ⊢
  simp only [formOp, LinearMap.add_apply, Pi.add_apply, compLeft_apply_apply, inner_add_left,
    inner_add_right, sum_add_distrib, h1, hu j i]

theorem formInner_self (g : (Fin r → Fin n × Fin n) → V) :
    formInner g g = ((∑ y, ‖g y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [formInner, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- If a finite sum of the squared norms `formInner (h p) (h p)` vanishes, every `h p` vanishes. -/
theorem eq_zero_of_sum_formInner_self {κ : Type*} (s : Finset κ)
    (h : κ → (Fin r → Fin n × Fin n) → V) (h0 : ∑ p ∈ s, formInner (h p) (h p) = 0) :
    ∀ p ∈ s, h p = 0 := by
  simp only [formInner_self] at h0
  rw [← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h0
  have h1 := (sum_eq_zero_iff_of_nonneg fun p _ => sum_nonneg fun y _ => sq_nonneg ‖h p y‖).mp h0
  intro p hp
  funext y
  have h2 := (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg ‖h p y‖).mp (h1 p hp) y (mem_univ _)
  simpa using h2

end Inner

end Langlands.Archimedean

import Langlands.Endoscopy.Real.RealEllipticSplittingStatement
import Langlands.Endoscopy.Real.RealEllipticDiscriminantStatement
import Langlands.LinearAlgebra.TypeDParityLattice

/-! # The spin torus and type D coroots in the elliptic splitting calculation -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticDiscriminant EllipticSplitting TypeDParityLattice

namespace EllipticSpin

abbrev Y (m : ℕ) := ↥(pairLattice (Half m))
abbrev Weight (m : ℕ) := Module.Dual ℤ (Y m)
abbrev X (m : ℕ) := Multiplicative (Weight m)

variable {m : ℕ}

/-- The characters coming from the diagonal torus in the vector representation. -/
def axis (i : Half m) : Weight m where
  toFun v := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project : Point (X m) →* EllipticCohomology.Points m where
  toFun t i := t (Multiplicative.ofAdd (axis i))
  map_one' := rfl
  map_mul' _ _ := rfl

variable [NeZero m]

def twice (i : Half m) : Y m := ⟨_, two_smul_single_mem i⟩

theorem twice_apply (i j : Half m) : (twice i).val j = if j = i then 2 else 0 := by
  simp [twice, Pi.single_apply, mul_ite, eq_comm]

theorem sum_even (v : Y m) : (∑ i, v.val i) % 2 = 0 := by
  obtain ⟨a, ha⟩ := (mem_pairLattice_iff v.val).mp v.property
  omega

/-- The all-positive half-spin weight. -/
def halfSum (m : ℕ) [NeZero m] : Weight m where
  toFun v := (∑ i, v.val i) / 2
  map_add' v w := by
    change (∑ i, (v.val i + w.val i)) / 2 = _
    rw [Finset.sum_add_distrib]
    have := sum_even v
    have := sum_even w
    omega
  map_smul' z v := by
    change (∑ i, z * v.val i) / 2 = z * ((∑ i, v.val i) / 2)
    rw [← Finset.mul_sum, Int.mul_ediv_assoc _ (Int.dvd_of_emod_eq_zero (sum_even v))]

@[simp] theorem halfSum_twice (i : Half m) : halfSum m (twice i) = 1 := by
  change (∑ j, (twice i).val j) / 2 = 1
  simp [twice_apply]

theorem double_halfSum : (2 : ℤ) • halfSum m = ∑ i : Half m, axis i := by
  ext v
  rw [LinearMap.sum_apply]
  change 2 * ((∑ i, v.val i) / 2) = ∑ i, v.val i
  have := sum_even v
  omega

def reflect (x : Weight m) : Weight m := x - x (twice none) • axis none

theorem reflect_apply (x : Weight m) (v : Y m) :
    reflect x v = x v - x (twice none) * v.val none := rfl

theorem reflect_reflect (x : Weight m) : reflect (reflect x) = x := by
  ext v
  rw [reflect_apply, reflect_apply, reflect_apply, twice_apply, ite_eq_left rfl]
  ring

def diagram (m : ℕ) [NeZero m] : MulAut (X m) :=
  AddEquiv.toMultiplicative {
    toFun := reflect
    invFun := reflect
    left_inv := reflect_reflect
    right_inv := reflect_reflect
    map_add' := by intro x y; simp only [reflect, LinearMap.add_apply, add_smul]; abel }

theorem diagram_apply (x : Weight m) : diagram m (Multiplicative.ofAdd x) =
    Multiplicative.ofAdd x / Multiplicative.ofAdd (axis none) ^ x (twice none) := rfl

theorem project_fixed (t : Point (X m)) :
    t ∈ fixed (diagram m) ↔ project t none = 1 := by
  constructor
  · intro ht
    have he := ht (Multiplicative.ofAdd (halfSum m))
    rw [diagram_apply, halfSum_twice, zpow_one, map_div] at he
    exact (div_eq_self.mp he)
  · intro ht x
    change t (diagram m (Multiplicative.ofAdd x.toAdd)) = t (Multiplicative.ofAdd x.toAdd)
    change t (Multiplicative.ofAdd (axis (m := m) none)) = 1 at ht
    rw [diagram_apply, map_div, map_zpow, ht, one_zpow, div_one]

theorem project_diagram (t : Point (X m)) : project (t.comp (diagram m).toMonoidHom) =
    EllipticCohomology.theta m (project t) := by
  funext i
  change t (diagram m (Multiplicative.ofAdd (axis i))) = _
  rw [diagram_apply, map_div, map_zpow]
  change _ / _ ^ (twice (m := m) none).val i = _
  rw [twice_apply]
  cases i with
  | none =>
    change _ / _ ^ (2 : ℤ) = (t (Multiplicative.ofAdd (axis (m := m) none)))⁻¹
    rw [show (2 : ℤ) = 1 + 1 by decide, zpow_add, zpow_one]
    simp [div_eq_mul_inv]
  | some i => simp only [reduceCtorEq, ↓reduceIte, zpow_zero, div_one]; rfl

omit [NeZero m] in
theorem project_sigma (t : Point (X m)) :
    project (sigma t) = EllipticCohomology.sigma m (project t) := rfl

/-- The upper chamber, with `none` ordered last and `true` denoting a sum. -/
abbrev Pair (m : ℕ) := Increasing m ⊕ Fin m
abbrev Upper (m : ℕ) := Pair m × Bool

def first : Pair m → Fin m
  | .inl p => p.val.1
  | .inr i => i

def second : Pair m → Half m
  | .inl p => some p.val.2
  | .inr _ => none

omit [NeZero m] in
theorem distinct (p : Pair m) : some (first p) ≠ second p := by
  cases p with
  | inl p => exact fun h => p.property.ne (Option.some.inj h)
  | inr _ => exact nofun

def coroot : Upper m → Y m
  | (p,true) => ⟨_, single_add_single_mem (distinct p)⟩
  | (p,false) => ⟨_, single_sub_single_mem (some (first p)) (second p)⟩

def exponent (r : Upper m) : X m →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x.toAdd (coroot r))
  map_one' := rfl
  map_mul' _ _ := rfl

def permute : Upper m → Upper m
  | (.inl p,b) => (.inl p,b)
  | (.inr i,b) => (.inr i,!b)

omit [NeZero m] in
theorem permute_permute : Function.Involutive (permute (m := m)) := by
  rintro ⟨p | i,b⟩ <;> simp [permute]

def swapLast (m : ℕ) : Equiv.Perm (Upper m) := permute_permute.toPerm

theorem coroot_permute (r : Upper m) : coroot (swapLast m r) =
    coroot r - (coroot r).val none • twice none := by
  change coroot (permute r) = _
  apply Subtype.ext
  funext j
  rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, twice_apply]
  rcases r with ⟨p | i,b⟩ <;> cases b <;> cases j <;>
    simp [permute, coroot, first, second, Pi.single_apply]

theorem exponent_diagram (r : Upper m) (x : X m) :
    exponent r (diagram m x) = exponent (swapLast m r) x := by
  change Multiplicative.ofAdd (reflect x.toAdd (coroot r)) =
    Multiplicative.ofAdd (x.toAdd (coroot (swapLast m r)))
  apply congrArg Multiplicative.ofAdd
  rw [reflect_apply, coroot_permute, map_sub, map_smul, smul_eq_mul, mul_comm]

/-- For a strictly decreasing positive sequence the vector ends in zero. -/
def extend (k : Fin m → ℝ) : Half m → ℝ
  | none => 0
  | some i => k i

def value (k : Fin m → ℝ) : Upper m → ℝ
  | (p,true) => k (first p) + extend k (second p)
  | (p,false) => k (first p) - extend k (second p)

omit [NeZero m] in
theorem value_pos {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (r : Upper m) : 0 < value k r := by
  rcases r with ⟨p | i,b⟩ <;> cases b
  · exact sub_pos.mpr (ha p.property)
  · exact add_pos (hp _) (hp _)
  all_goals simpa [value, first, second, extend] using hp i

omit [NeZero m] in
theorem value_swap (k : Fin m → ℝ) (r : Upper m) : value k (swapLast m r) = value k r := by
  change value k (permute r) = _
  rcases r with ⟨p | i,b⟩ <;> cases b <;> simp [permute, value, first, second, extend]

def phase : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)

def data {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (r : Upper m) : ℂˣ :=
  Units.mk0 ((value k r : ℂ) * -Complex.I)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (value_pos ha hp r).ne') phase.ne_zero)

omit [NeZero m] in
theorem data_swap {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) (r : Upper m) :
    data ha hp (swapLast m r) = data ha hp r := by
  apply Units.ext
  simp [data, value_swap]

theorem correction_data {k : Fin m → ℝ} (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    correction exponent (data ha hp) ∈ fixed (diagram m) ∧
    ∃ c : Point (X m), correction exponent (data ha hp) =
      delta c * correction exponent (fun _ => phase) := by
  refine ⟨correction_fixed _ _ _ (swapLast m) exponent_diagram (data_swap ha hp), ?_⟩
  exact rescale _ fun r => ⟨value k r, value_pos ha hp r, rfl⟩

/-- Coroots joining each ordinary coordinate to the last, together with twice
that last coordinate. -/
def generator : Half m → Y m
  | none => twice none
  | some i => coroot (.inr i,false)

def coordinate : Half m → Weight m
  | none => halfSum m
  | some i => axis (some i)

theorem coordinate_generator (i j : Half m) :
    coordinate i (generator j) = if i = j then 1 else 0 := by
  cases i <;> cases j <;> simp [coordinate, generator, axis, coroot,
    first, second, Pi.single_apply, halfSum, twice]

theorem decompose (v : Y m) : ∑ i, coordinate i v • generator i = v := by
  apply Subtype.ext
  rw [Fintype.sum_option, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_sum]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Submodule.coe_smul_of_tower,
    smul_eq_mul, generator, twice_apply, coordinate, coroot, first, second, Pi.sub_apply]
  cases j with
  | some j => simp [axis, Pi.single_apply]
  | none =>
    have he := sum_even v
    rw [Fintype.sum_option] at he
    simp [axis, halfSum, Fintype.sum_option]
    omega

theorem weight_decompose (x : Weight m) : ∑ i, x (generator i) • coordinate i = x := by
  ext v
  rw [LinearMap.sum_apply]
  conv => rhs; rw [← decompose v, map_sum]
  simp [map_smul, mul_comm]

theorem generator_last (i : Fin m) : generator (m := m) none =
    coroot (.inr i,true) - coroot (.inr i,false) := by
  apply Subtype.ext
  funext j
  cases j <;> simp [generator, twice_apply, coroot, first, second, Pi.single_apply]

theorem coroots_span : Submodule.span ℤ (Set.range (coroot (m := m))) = ⊤ := by
  let L := Submodule.span ℤ (Set.range (coroot (m := m)))
  have hc (r : Upper m) : coroot r ∈ L := Submodule.subset_span ⟨r,rfl⟩
  have hg (j : Half m) : generator j ∈ L := by
    cases j with
    | some i => exact hc (.inr i,false)
    | none => rw [generator_last (0 : Fin m)]; exact L.sub_mem (hc _) (hc _)
  apply top_unique
  intro v _
  rw [← decompose v]
  exact L.sum_mem fun j _ => L.smul_mem _ (hg j)

theorem coroots_separate (x y : X m) (h : ∀ r, exponent r x = exponent r y) : x = y := by
  have h' (r : Upper m) : x.toAdd (coroot r) = y.toAdd (coroot r) :=
    congrArg Multiplicative.toAdd (h r)
  have he (j : Half m) : x.toAdd (generator j) = y.toAdd (generator j) := by
    cases j with
    | some i => exact h' (.inr i,false)
    | none => rw [generator_last (0 : Fin m), map_sub, map_sub, h', h']
  apply Multiplicative.toAdd.injective
  exact (weight_decompose x.toAdd).symm.trans (by simp_rw [he]; exact weight_decompose y.toAdd)

theorem weight_product (x : Weight m) :
    ∏ i, Multiplicative.ofAdd (coordinate i) ^ x (generator i) = Multiplicative.ofAdd x := by
  conv => rhs; rw [← weight_decompose x]
  rw [ofAdd_sum]
  rfl

theorem square_halfSum : Multiplicative.ofAdd (halfSum m) ^ 2 =
    ∏ i : Half m, Multiplicative.ofAdd (axis i) := by
  rw [← ofAdd_sum, ← double_halfSum, sq, show (2 : ℤ) = 1 + 1 by decide, add_smul, one_smul]
  rfl

end EllipticSpin

open EllipticSpin

universe u

/-- The spin torus as a square-root cover of the vector torus on points with
values in any commutative group. -/
def RealEllipticSpinStatement : Prop :=
  ∀ (m : ℕ) [NeZero m] (C : Type u) [CommGroup C] (a : Half m → C) (z : C),
    z ^ 2 = ∏ i, a i ↔ ∃! t : X m →* C,
      (∀ i, t (Multiplicative.ofAdd (axis i)) = a i) ∧ t (Multiplicative.ofAdd (halfSum m)) = z

end Langlands.Endoscopy.Real

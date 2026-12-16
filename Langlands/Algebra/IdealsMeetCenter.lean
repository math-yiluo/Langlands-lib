import Langlands.MathlibBase

/-! # Two-sided ideals that meet the center

`IdealsMeetCenter R` says that every nonzero two-sided ideal of `R` contains a nonzero
central element. The property holds for matrix rings over commutative rings, passes to and
from products, is invariant under ring isomorphisms, and descends from a scalar
extension `E ⊗[F] A` by a field extension `E/F` to `A`. A nontrivial ring with this property
whose nonzero central elements are units is simple.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.Algebra

/-- Every nonzero two-sided ideal of `R` contains a nonzero central element. -/
def IdealsMeetCenter (R : Type*) [Ring R] : Prop :=
  ∀ I : TwoSidedIdeal R, ∀ r ∈ I, r ≠ 0 → ∃ z ∈ I, z ∈ Set.center R ∧ z ≠ 0

namespace IdealsMeetCenter

theorem of_ringEquiv {R S : Type*} [Ring R] [Ring S] (f : R ≃+* S) (h : IdealsMeetCenter R) :
    IdealsMeetCenter S := by
  intro I s hs hs0
  obtain ⟨z, hz, hzc, hz0⟩ := h (TwoSidedIdeal.comap f I) (f.symm s)
    (by rw [TwoSidedIdeal.mem_comap]; simpa using hs) (by simpa using hs0)
  refine ⟨f z, by simpa [TwoSidedIdeal.mem_comap] using hz, ?_, by simpa using hz0⟩
  rw [Semigroup.mem_center_iff] at hzc ⊢
  intro g
  simpa using congrArg f (hzc (f.symm g))

/-- Matrix rings over commutative rings: a nonzero entry `r a b` gives the scalar
matrix `(r a b) • 1 = ∑ k, E_{k a} r E_{b k}`. -/
theorem matrix (S : Type*) [CommRing S] (n : Type*) [Fintype n] [DecidableEq n] :
    IdealsMeetCenter (Matrix n n S) := by
  intro I r hr hr0
  obtain ⟨a, b, hab⟩ : ∃ a b, r a b ≠ 0 := by
    by_contra h
    push Not at h
    exact hr0 (Matrix.ext h)
  have hsum : (∑ k, Matrix.single k a (1 : S) * r * Matrix.single b k 1) =
      Matrix.scalar n (r a b) := by
    simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ite_false]
      exact Finset.sum_eq_zero fun c _ => by simp only [ite_eq_right_iff]; exact fun h => absurd (h.1.symm.trans h.2) hij
  refine ⟨Matrix.scalar n (r a b), ?_, ?_, ?_⟩
  · rw [← hsum]
    exact sum_mem fun k _ =>
      TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ hr)
  · rw [Matrix.center_eq_range]
    exact ⟨_, rfl⟩
  · intro h
    exact hab (by simpa using congrFun (congrFun h a) a)

/-- A product of rings in which nonzero ideals meet the center has the same property. -/
theorem pi {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]
    (h : ∀ i, IdealsMeetCenter (R i)) : IdealsMeetCenter (∀ i, R i) := by
  intro I r hr hr0
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hr0 (funext h')
  let Ji : TwoSidedIdeal (R i) := TwoSidedIdeal.mk' {s | Pi.single i s ∈ I}
    (by simp [I.zero_mem])
    (fun {x y} hx hy => by simpa [Pi.single_add] using I.add_mem hx hy)
    (fun {x} hx => by simpa [Pi.single_neg] using I.neg_mem hx)
    (fun {x y} hy => by
      have := I.mul_mem_left (Pi.single i x) _ hy
      simpa [← Pi.single_mul] using this)
    (fun {x y} hx => by
      have := I.mul_mem_right _ (Pi.single i y) hx
      simpa [← Pi.single_mul] using this)
  have hri : r i ∈ Ji := by
    rw [TwoSidedIdeal.mem_mk']
    have := I.mul_mem_left (Pi.single i 1) _ hr
    have heq : Pi.single i (1 : R i) * r = Pi.single i (r i) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    simpa [heq] using this
  obtain ⟨z, hz, hzc, hz0⟩ := h i Ji (r i) hri hi
  refine ⟨Pi.single i z, by simpa [Ji, TwoSidedIdeal.mem_mk'] using hz, ?_, by simpa using hz0⟩
  rw [Semigroup.mem_center_iff] at hzc ⊢
  intro g
  ext j
  by_cases hj : j = i
  · subst hj
    simpa using hzc (g j)
  · simp [hj]

/-- A factor of a product in which nonzero ideals meet the center has the same property. -/
theorem pi_factor {ι : Type*} [DecidableEq ι] {R : ι → Type*} [∀ i, Ring (R i)]
    (h : IdealsMeetCenter (∀ i, R i)) (i : ι) : IdealsMeetCenter (R i) := by
  intro J s hs hs0
  let I : TwoSidedIdeal (∀ i, R i) := TwoSidedIdeal.mk'
    {x | x i ∈ J ∧ ∀ j, j ≠ i → x j = 0}
    (by simp [J.zero_mem])
    (fun {x y} hx hy => ⟨J.add_mem hx.1 hy.1, fun j hj => by simp [hx.2 j hj, hy.2 j hj]⟩)
    (fun {x} hx => ⟨J.neg_mem hx.1, fun j hj => by simp [hx.2 j hj]⟩)
    (fun {x y} hy => ⟨J.mul_mem_left _ _ hy.1, fun j hj => by simp [hy.2 j hj]⟩)
    (fun {x y} hx => ⟨J.mul_mem_right _ _ hx.1, fun j hj => by simp [hx.2 j hj]⟩)
  have hsI : Pi.single i s ∈ I := by
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨by simpa using hs, fun j hj => by simp [hj]⟩
  obtain ⟨z, hz, hzc, hz0⟩ := h I (Pi.single i s) hsI (by simpa using hs0)
  rw [TwoSidedIdeal.mem_mk'] at hz
  refine ⟨z i, hz.1, ?_, ?_⟩
  · rw [Semigroup.mem_center_iff] at hzc ⊢
    intro g
    simpa using congrFun (hzc (Pi.single i g)) i
  · intro hzi
    apply hz0
    ext j
    by_cases hj : j = i
    · subst hj
      exact hzi
    · exact hz.2 j hj

section ScalarExtension

variable {F E A : Type*} [Field F] [Field E] [Algebra F E] [Ring A] [Algebra F A]

/-- The `F`-linear map `E ⊗ A → A`, `t ⊗ a ↦ φ t • a`, for an `F`-linear functional `φ`
on `E`. -/
def functionalSlice (φ : E →ₗ[F] F) : E ⊗[F] A →ₗ[F] A :=
  TensorProduct.lift ((LinearMap.lsmul F A).compl₁₂ φ LinearMap.id)

@[simp]
theorem functionalSlice_tmul (φ : E →ₗ[F] F) (t : E) (a : A) :
    functionalSlice φ (t ⊗ₜ[F] a) = φ t • a := by
  simp [functionalSlice]

theorem functionalSlice_mul_left (φ : E →ₗ[F] F) (t : E) (b : A) (x : E ⊗[F] A) :
    functionalSlice φ ((t ⊗ₜ[F] b) * x) =
      b * functionalSlice (φ.comp (LinearMap.mulLeft F t)) x := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [mul_add, hx, hy]

theorem functionalSlice_mul_right (φ : E →ₗ[F] F) (t : E) (b : A) (x : E ⊗[F] A) :
    functionalSlice φ (x * (t ⊗ₜ[F] b)) =
      functionalSlice (φ.comp (LinearMap.mulRight F t)) x * b := by
  induction x using TensorProduct.inductionOn with
  | tmul s a => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp [add_mul, hx, hy]

theorem functionalSlice_mem_center (φ : E →ₗ[F] F) {x : E ⊗[F] A}
    (hx : x ∈ Set.center (E ⊗[F] A)) : functionalSlice φ x ∈ Set.center A := by
  rw [Semigroup.mem_center_iff] at hx ⊢
  intro b
  have h := congrArg (functionalSlice φ) (hx ((1 : E) ⊗ₜ[F] b))
  rw [functionalSlice_mul_left, functionalSlice_mul_right] at h
  have h1 : φ.comp (LinearMap.mulLeft F (1 : E)) = φ := by ext; simp
  have h2 : φ.comp (LinearMap.mulRight F (1 : E)) = φ := by ext; simp
  rw [h1, h2] at h
  exact h

theorem exists_functionalSlice_ne_zero {x : E ⊗[F] A} (hx : x ≠ 0) :
    ∃ φ : E →ₗ[F] F, functionalSlice φ x ≠ 0 := by
  classical
  let ℬ := Module.Free.chooseBasis F E
  have hne : TensorProduct.equivFinsuppOfBasisLeft ℬ x ≠ 0 := by
    simpa using hx
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  refine ⟨ℬ.coord i, ?_⟩
  have key : ∀ y : E ⊗[F] A,
      functionalSlice (ℬ.coord i) y = TensorProduct.equivFinsuppOfBasisLeft ℬ y i := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul s a => simp
    | add y z hy hz => simp [hy, hz]
  rw [key]
  exact hi

/-- The property descends along scalar extension by a field. -/
theorem of_scalarExtension (h : IdealsMeetCenter (E ⊗[F] A)) : IdealsMeetCenter A := by
  intro I a ha ha0
  let J : TwoSidedIdeal (E ⊗[F] A) := TwoSidedIdeal.mk'
    {x | ∀ φ : E →ₗ[F] F, functionalSlice φ x ∈ I}
    (fun φ => by simp [I.zero_mem])
    (fun {x y} hx hy φ => by simpa using I.add_mem (hx φ) (hy φ))
    (fun {x} hx φ => by simpa using I.neg_mem (hx φ))
    (fun {x y} hy => by
      induction x using TensorProduct.inductionOn with
      | tmul t b =>
        intro φ
        rw [functionalSlice_mul_left]
        exact I.mul_mem_left _ _ (hy _)
      | add x x' hx hx' =>
        intro φ
        simpa [add_mul] using I.add_mem (hx φ) (hx' φ))
    (fun {x y} hx => by
      induction y using TensorProduct.inductionOn with
      | tmul t b =>
        intro φ
        rw [functionalSlice_mul_right]
        exact I.mul_mem_right _ _ (hx _)
      | add y y' hy hy' =>
        intro φ
        simpa [mul_add] using I.add_mem (hy φ) (hy' φ))
  have haJ : (1 : E) ⊗ₜ[F] a ∈ J := by
    rw [TwoSidedIdeal.mem_mk']
    intro φ
    rw [functionalSlice_tmul, Algebra.smul_def]
    exact I.mul_mem_left _ _ ha
  have ha0' : (1 : E) ⊗ₜ[F] a ≠ 0 := by
    intro h0
    apply ha0
    obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[F] F, φ 1 ≠ 0 := by
      by_contra h'
      push Not at h'
      exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff F (1 : E)).mp h')
    have := congrArg (functionalSlice φ) h0
    rw [functionalSlice_tmul, map_zero] at this
    exact (smul_eq_zero.mp this).resolve_left hφ
  obtain ⟨z, hz, hzc, hz0⟩ := h J _ haJ ha0'
  obtain ⟨φ, hφ⟩ := exists_functionalSlice_ne_zero hz0
  exact ⟨functionalSlice φ z, (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp hz φ,
    functionalSlice_mem_center φ hzc, hφ⟩

end ScalarExtension

/-- A nontrivial ring in which nonzero ideals meet the center and nonzero central elements
are units is simple. -/
theorem isSimpleRing {R : Type*} [Ring R] [Nontrivial R] (h : IdealsMeetCenter R)
    (hu : ∀ z ∈ Set.center R, z ≠ 0 → IsUnit z) : IsSimpleRing R := by
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    obtain ⟨r, hr, hr0⟩ : ∃ r ∈ I, r ≠ 0 := by
      by_contra h'
      push Not at h'
      exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot R).mpr (h' x hx))
    obtain ⟨z, hz, hzc, hz0⟩ := h I r hr hr0
    obtain ⟨u, rfl⟩ := hu z hzc hz0
    rw [← TwoSidedIdeal.one_mem_iff]
    simpa using I.mul_mem_left (↑u⁻¹ : R) _ hz

end IdealsMeetCenter

end Langlands.Algebra

import Langlands.Endoscopy.GenericIntertwining.FrameWeightTransportStatement
import Langlands.Endoscopy.Classical.TitsCompatibilityProof

/-! # Weyl transport of frame weight data and block characters -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Aubert.General
open scoped Classical Pointwise

universe g l t

namespace ArthurNormalization

variable {k : Kind} {n : ℕ} {K : Type l} [Field K] {G : Type g} [Group G]
  {L M : Levi k n} {a : Signed n} {U : Frame k n K G} {x : G}

private theorem rows (hu : U.Faithful) (hx : U.read x = matrix k K a) :
    Function.Bijective (row k a) ∧ ∀ i, coeff k K a i ≠ 0 := by
  have hs : Function.Surjective (row k a) := by
    intro i
    by_contra! h
    have e : (U.read x * U.read x⁻¹) i i = 1 := by
      rw [← hu.2.2, mul_inv_cancel, hu.2.1, Matrix.one_apply_eq]
    simp [hx, Matrix.mul_apply, matrix, h] at e
  refine ⟨⟨Finite.injective_iff_surjective.mpr hs, hs⟩, ?_⟩
  intro i hi
  have e : (U.read x⁻¹ * U.read x) i i = 1 := by
    rw [← hu.2.2, inv_mul_cancel, hu.2.1, Matrix.one_apply_eq]
  simp [hx, Matrix.mul_apply, matrix, hi] at e

theorem monomial_support (hu : U.Faithful) (hx : U.read x = matrix k K a) (h : G) (i j : Coord k n) :
    U.read (x * h * x⁻¹) (row k a i) (row k a j) ≠ 0 ↔ U.read h i j ≠ 0 := by
  obtain ⟨hr, hc⟩ := rows hu hx
  have e : U.read x * U.read h = U.read (x * h * x⁻¹) * U.read x := by
    rw [← hu.2.2, ← hu.2.2, inv_mul_cancel_right]
  rw [hx] at e
  have f := congrArg (fun Z : Matrix (Coord k n) (Coord k n) K => Z (row k a i) j) e
  have eq : coeff k K a i * U.read h i j =
      U.read (x * h * x⁻¹) (row k a i) (row k a j) * coeff k K a j := by
    simpa only [Matrix.mul_apply, matrix, hr.1.eq_iff, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true] using f
  rw [← mul_ne_zero_iff_right (hc j), ← eq, mul_ne_zero_iff_left (hc i)]

theorem nonnegativeOn_conjugate (hu : U.Faithful) (hx : U.read x = matrix k K a)
    (ha : a.valid k) (H : Subgroup G) (y : Lattice n) :
    NonnegativeOn U (conjugateSubgroup x H) (a.act y) ↔ NonnegativeOn U H y := by
  constructor
  · intro h b hb i j hij
    have he : x * b * x⁻¹ ∈ conjugateSubgroup x H := by simpa [mul_assoc] using hb
    simpa only [exponent_act_row ha] using h _ he _ _ ((monomial_support hu hx _ i j).mpr hij)
  · intro h b hb i j hij
    obtain ⟨i,rfl⟩ := (rows hu hx).1.2 i
    obtain ⟨j,rfl⟩ := (rows hu hx).1.2 j
    rw [exponent_act_row ha, exponent_act_row ha]
    exact h _ ((mem_conjugateSubgroup _ _ _).mp hb) _ _
      ((monomial_support hu hx _ i j).mp (by simpa [mul_assoc] using hij))

theorem positiveOn_conjugate (hu : U.Faithful) (hx : U.read x = matrix k K a)
    (ha : a.valid k) (hc : ∀ y, a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter)
    (H : Subgroup G) (r : Lattice n) :
    PositiveOn U M (conjugateSubgroup x H) (a.act r) ↔ PositiveOn U L H r := by
  constructor
  · rintro ⟨z,hz,h,e⟩
    obtain ⟨y,rfl⟩ := Function.RightInverse.surjective (Signed.act_inverse_act a) z
    rw [Signed.dotProduct_act] at e
    exact ⟨y,(hc y).mp hz,(nonnegativeOn_conjugate hu hx ha H y).mp h,e⟩
  · rintro ⟨y,hy,h,e⟩
    exact ⟨a.act y,(hc y).mpr hy,(nonnegativeOn_conjugate hu hx ha H y).mpr h,
      by rwa [Signed.dotProduct_act]⟩

private theorem commute_iff (hu : U.Faithful) (hx : U.read x = matrix k K a) (ha : a.valid k)
    (b : G) (y : Lattice n) (t : Kˣ) :
    U.read (x * b * x⁻¹) * torus k K (a.act y) t = torus k K (a.act y) t * U.read (x * b * x⁻¹) ↔
    U.read b * torus k K y t = torus k K y t * U.read b := by
  have e : U.read x * torus k K y t = torus k K (a.act y) t * U.read x := by
    rw [hx, matrix_mul_torus ha]
  have f : U.read x * U.read b = U.read (x * b * x⁻¹) * U.read x := by
    rw [← hu.2.2, ← hu.2.2, inv_mul_cancel_right]
  have left (B C : Square k n K) : U.read x * B = U.read x * C ↔ B = C := by
    refine ⟨fun h => ?_, congrArg _⟩
    have h' := congrArg (U.read x⁻¹ * ·) h
    simpa only [← mul_assoc, ← hu.2.2, inv_mul_cancel, hu.2.1, one_mul] using h'
  have right (B C : Square k n K) : B * U.read x = C * U.read x ↔ B = C := by
    refine ⟨fun h => ?_, congrArg (· * U.read x)⟩
    have h' := congrArg (· * U.read x⁻¹) h
    simpa only [mul_assoc, ← hu.2.2, mul_inv_cancel, hu.2.1, mul_one] using h'
  rw [← right, ← left (U.read b * torus k K y t), ← mul_assoc (U.read x),
    ← mul_assoc (U.read x), f, e]
  simp only [mul_assoc, f, e]

theorem centralIn_conjugate (hu : U.Faithful) (hx : U.read x = matrix k K a) (ha : a.valid k)
    (J : Subgroup G) (y : Lattice n) :
    CentralIn U (conjugateSubgroup x J) (a.act y) ↔ CentralIn U J y := by
  constructor
  · intro h b hb t
    exact (commute_iff hu hx ha b y t).mp (h _ (by simpa [mul_assoc] using hb) t)
  · intro h b hb t
    have e := (commute_iff hu hx ha _ y t).mpr (h _ ((mem_conjugateSubgroup _ _ _).mp hb) t)
    simpa [mul_assoc] using e

theorem leviWeights_conjugate (hu : U.Faithful) (hx : U.read x = matrix k K a)
    (ha : a.valid k) (hc : ∀ y, a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter)
    (J H : Subgroup G) :
    leviWeights U M (conjugateSubgroup x J) (conjugateSubgroup x H) =
      (leviWeights U L J H).map (weightTransport a).toEmbedding := by
  ext γ
  obtain ⟨β,rfl⟩ := (weightTransport a).surjective γ
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  simp only [leviWeights, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨s,⟨hs,h,hJ⟩,he⟩
    obtain ⟨r,rfl⟩ := Function.RightInverse.surjective (Signed.act_inverse_act a) s
    refine ⟨r,⟨?_,(positiveOn_conjugate hu hx ha hc H r).mp h,?_⟩,(weightTransport a).injective ?_⟩
    · have hr := Coroot.act_mem_union (Signed.valid_inverse ha) hs
      rwa [Signed.inverse_act_act] at hr
    · intro y hy hC
      simpa only [Signed.dotProduct_act] using hJ _ ((hc y).mpr hy)
        ((centralIn_conjugate hu hx ha J y).mpr hC)
    · rw [weightTransport_restrict a hc, he]
  · rintro ⟨r,⟨hr,h,hJ⟩,rfl⟩
    refine ⟨a.act r,⟨Coroot.act_mem_union ha hr,(positiveOn_conjugate hu hx ha hc H r).mpr h,?_⟩,
      (weightTransport_restrict a hc r).symm⟩
    intro z hz hC
    obtain ⟨y,rfl⟩ := Function.RightInverse.surjective (Signed.act_inverse_act a) z
    rw [Signed.dotProduct_act]
    exact hJ _ ((hc y).mp hz) ((centralIn_conjugate hu hx ha J y).mp hC)

variable [TopologicalSpace G] [NonarchimedeanGroup G] {D D' : Parabolic G}

theorem ExponentsMatch.conjugate (hu : U.Faithful) (b : Lift D D')
    (hx : U.read b.rep = matrix k K a) (ha : a.valid k)
    (hc : ∀ y, a.act y ∈ M.splitCenter ↔ y ∈ L.splitCenter)
    {ι : Type t} [Fintype ι] {H : D.M →* Multiplicative (ι → ℤ)} {q qF : ℝ}
    {ϖ : Kˣ} {wt : ι → Lattice n} (h : ExponentsMatch U L H q qF ϖ wt) :
    ExponentsMatch U M (H.comp b.levi.symm.toMonoidHom) q qF ϖ (fun i => a.act (wt i)) := by
  refine ⟨fun i => (hc _).mpr (h.1 i), ?_⟩
  intro z hz
  obtain ⟨y,rfl⟩ := Function.RightInverse.surjective (Signed.act_inverse_act a) z
  obtain ⟨m,hm,hs⟩ := h.2 y ((hc y).mp hz)
  refine ⟨b.levi m, ?_, ?_⟩
  · change U.read (b.rep * (m : G) * b.rep⁻¹) = _
    rw [hu.2.2, hu.2.2, hm, hx, matrix_mul_torus ha, mul_assoc, ← hx, ← hu.2.2,
      mul_inv_cancel, hu.2.1, mul_one]
  · intro s
    rw [unramifiedCharacter_comp]
    change (unramifiedCharacter H q s (b.levi.symm (b.levi m)) : ℂ) = _
    simp only [ContinuousMulEquiv.symm_apply_apply, Signed.dotProduct_act, hs]

end ArthurNormalization

open ArthurNormalization

theorem frameWeightTransport : FrameWeightTransportStatement.{g,l,t} := by
  intro k n K _ G _ _ _ U L M D E x a hu ha hx hc
  refine ⟨leviWeights_conjugate hu hx ha hc, ?_⟩
  intro ι _ H q qF ϖ wt h
  exact h.conjugate hu x hx ha hc

end Langlands.Endoscopy.GenericIntertwining

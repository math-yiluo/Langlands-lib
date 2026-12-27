import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointAlgebra

/-! # The classical matrix model of the adjoint representation -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight PinnedRoot OppositeRoot
open scoped Matrix Classical

namespace ClassicalAdjoint

section Blocks

variable {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ} (ξ : Fin m → T)

/-- Block matrices for a class function are those commuting with the diagonal
matrices constant on classes. -/
theorem blocks_iff_commute {M : Mat m} :
    Blocks ξ false M ↔ ∀ f : T → ℂ,
      Matrix.diagonal (f ∘ ξ) * M = M * Matrix.diagonal (f ∘ ξ) := by
  constructor
  · intro hM f
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp]
    by_cases h : M a b = 0
    · simp [h]
    · have h' := hM a b h
      simp only [Bool.false_eq_true, ↓reduceIte] at h'
      rw [h']; ring
  · intro hM a b hab
    have h := congrFun (congrFun (hM fun x => if x = ξ a then 1 else 0) a) b
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp, ↓reduceIte,
      one_mul] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hne
    have hne' : ¬ ξ b = ξ a := fun e => hne e.symm
    simp only [hne', ↓reduceIte, mul_zero] at h
    exact hab h

theorem blocks_mul {M N : Mat m} (hM : Blocks ξ false M) (hN : Blocks ξ false N) :
    Blocks ξ false (M * N) := by
  rw [blocks_iff_commute] at *
  intro f
  rw [← Matrix.mul_assoc, hM f, Matrix.mul_assoc, hN f, Matrix.mul_assoc]

theorem blocks_inv {M : GL (Fin m) ℂ} (hM : Blocks ξ false M.val) :
    Blocks ξ false (M⁻¹).val := by
  rw [blocks_iff_commute] at *
  intro f
  have h := hM f
  calc Matrix.diagonal (f ∘ ξ) * (M⁻¹).val
      = (M⁻¹).val * (M.val * Matrix.diagonal (f ∘ ξ)) * (M⁻¹).val := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (M⁻¹).val * (Matrix.diagonal (f ∘ ξ) * M.val) * (M⁻¹).val := by rw [h]
    _ = (M⁻¹).val * Matrix.diagonal (f ∘ ξ) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

/-- The submatrix on the coordinates of one class. -/
abbrev classSub (γ : T) (M : Mat m) : Matrix {a // ξ a = γ} {a // ξ a = γ} ℂ :=
  M.submatrix Subtype.val Subtype.val

/-- On a class, the product with a block matrix on the left only involves the
coordinates of that class. -/
theorem classSub_mul {M : Mat m} (hM : Blocks ξ false M) (N : Mat m) (γ : T) :
    classSub ξ γ (M * N) = classSub ξ γ M * classSub ξ γ N := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  have hz : ∀ c ∈ (Finset.univ : Finset (Fin m)),
      c ∉ Finset.univ.filter (fun c => ξ c = γ) → M a.val c * N c b.val = 0 := by
    intro c _ hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases h : M a.val c = 0
    · simp [h]
    · have h' := hM a.val c h
      simp only [Bool.false_eq_true, ↓reduceIte] at h'
      exact absurd (h'.symm.trans a.2) hc
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_subtype (p := fun c => ξ c = γ) _ (fun c => by simp)]

end Blocks

section Gram

variable {k : Kind} {n : ℕ}

theorem size_cases (hk : k ≠ .linear) : size k n = 2 * n ∨ size k n = 2 * n + 1 := by
  cases k <;> first | exact absurd rfl hk | (left; rfl) | (right; rfl)

theorem weight_of_lt {a : Fin (size k n)} (h : a.val < n) : weight k n a = axis ⟨a.val, h⟩ := by
  simp only [weight, h, ↓reduceDIte]

theorem weight_of_rev_lt {a : Fin (size k n)} (h₁ : ¬ a.val < n) (h : a.rev.val < n) :
    weight k n a = -axis ⟨a.rev.val, h⟩ := by
  simp only [weight, h₁, h, ↓reduceDIte]

theorem weight_of_not_lt {a : Fin (size k n)} (h₁ : ¬ a.val < n) (h₂ : ¬ a.rev.val < n) :
    weight k n a = 0 := by
  simp only [weight, h₁, h₂, ↓reduceDIte]

/-- Outside the linear case, reversing a coordinate negates its weight. -/
theorem weight_rev (hk : k ≠ .linear) (a : Fin (size k n)) :
    weight k n a.rev = -weight k n a := by
  have hs := size_cases (n := n) hk
  have hr := Fin.val_rev a
  by_cases h1 : a.val < n
  · have h2 : ¬ a.rev.val < n := by omega
    have h3 : a.rev.rev.val < n := by rw [Fin.rev_rev]; exact h1
    rw [weight_of_rev_lt h2 h3, weight_of_lt h1]
    congr 2
    exact Fin.ext (by simp)
  · by_cases h2 : a.rev.val < n
    · rw [weight_of_lt h2, weight_of_rev_lt h1 h2, neg_neg]
    · have h3 : ¬ a.rev.rev.val < n := by rw [Fin.rev_rev]; exact h1
      rw [weight_of_not_lt h2 h3, weight_of_not_lt h1 h2, neg_zero]

open scoped Classical in
theorem restrict_axis_apply (L : Levi k n) (i : Fin n) (y : Lattice n) :
    restrict L (axis i) y = if y ∈ L.splitCenter then y i else 0 := by
  simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axis]
  split_ifs <;> simp [single_dotProduct]

/-- The sign of the entry of the Gram matrix in row `a`. -/
def gramSign (k : Kind) (n : ℕ) (a : Fin (size k n)) : ℂ :=
  if k = .odd ∧ n ≤ a.val then -1 else 1

theorem gram_apply (a b : Fin (size k n)) :
    gram k n a b = if b = a.rev then gramSign k n a else 0 := rfl

theorem gramSign_mul_rev (a : Fin (size k n)) :
    gramSign k n a * gramSign k n a.rev = if k = .odd then -1 else 1 := by
  unfold gramSign
  by_cases hk : k = .odd
  · subst hk
    have hs : size .odd n = 2 * n := rfl
    have hr := Fin.val_rev a
    by_cases ha : n ≤ a.val
    · have : ¬ n ≤ a.rev.val := by omega
      simp only [true_and, ha, this, ↓reduceIte]; norm_num
    · have : n ≤ a.rev.val := by omega
      simp only [true_and, ha, this, ↓reduceIte]; norm_num
  · simp [hk]

theorem gramSign_ne_zero (a : Fin (size k n)) : gramSign k n a ≠ 0 := by
  unfold gramSign; split_ifs <;> norm_num

/-- The square of the Gram matrix is `-1` for `Sp 2n` and `1` otherwise. -/
theorem gram_mul_gram :
    gram k n * gram k n = (if k = .odd then (-1 : ℂ) else 1) • (1 : Mat (size k n)) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single a.rev]
  · rw [gram_apply, gram_apply, Fin.rev_rev, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hb : b = a
    · subst hb
      simp only [↓reduceIte, mul_one, gramSign_mul_rev]
    · have hb' : ¬ a = b := fun h => hb h.symm
      simp [hb, hb']
  · intro c _ hc
    simp only [gram_apply, hc, ↓reduceIte, zero_mul]
  · simp

theorem gram_map_star : (gram k n).map (starRingEnd ℂ) = gram k n := by
  ext a b
  simp only [Matrix.map_apply, gram, Matrix.of_apply]
  split_ifs <;> simp

theorem transpose_lie_aux {Y : Mat (size k n)} (h : Yᵀ * gram k n + gram k n * Y = 0) :
    Y * gram k n + gram k n * Yᵀ = 0 := by
  have h2 : gram k n * (Yᵀ * gram k n + gram k n * Y) * gram k n = 0 := by
    rw [h, Matrix.mul_zero, Matrix.zero_mul]
  have e : gram k n * (Yᵀ * gram k n + gram k n * Y) * gram k n =
      (if k = .odd then (-1 : ℂ) else 1) • (Y * gram k n + gram k n * Yᵀ) := by
    rw [Matrix.mul_add, Matrix.add_mul]
    calc gram k n * (Yᵀ * gram k n) * gram k n + gram k n * (gram k n * Y) * gram k n
        = gram k n * Yᵀ * (gram k n * gram k n) + (gram k n * gram k n) * Y * gram k n := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [gram_mul_gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.one_mul, ← smul_add, add_comm]
  rw [e] at h2
  have hε : (if k = .odd then (-1 : ℂ) else 1) ≠ 0 := by split_ifs <;> norm_num
  exact (smul_eq_zero.mp h2).resolve_left hε

/-- The dual Lie algebra is closed under conjugate transpose. -/
theorem conjTranspose_mem {X : Mat (size k n)} (hX : X ∈ lie k n) : Xᴴ ∈ lie k n := by
  intro hk
  have h0 : Xᵀ * gram k n + gram k n * X = 0 := hX hk
  have h : (Xᵀ * gram k n + gram k n * X).map (starRingEnd ℂ) = 0 := by
    rw [h0]; ext; simp
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    gram_map_star] at h
  have e : Xᴴ = (X.map (starRingEnd ℂ))ᵀ := by
    ext a b; simp [Matrix.conjTranspose_apply]
  rw [e, Matrix.transpose_transpose]
  exact transpose_lie_aux h

end Gram

section Twists

variable {k : Kind} {n : ℕ} {L : Levi k n}

open scoped Classical in
theorem restrict_axis_last (ht : Twist.orthogonal.Fits L) (i : Fin n) (hi : i.val + 1 = n) :
    restrict L (axis i) = 0 := by
  funext y
  rw [restrict_axis_apply]
  split_ifs with hy
  · obtain ⟨h1, -⟩ := hy
    have h2 := congrFun h1 i
    rw [ht.2 y i] at h2
    simp only [hi, ↓reduceIte] at h2
    simp only [Pi.zero_apply]; omega
  · rfl

/-- The middle exchange preserves restricted weights for the nonsplit even
orthogonal form. -/
theorem restrict_weight_middle (ht : Twist.orthogonal.Fits L) (a : Fin (size k n)) :
    restrict L (weight k n (middle k n a)) = restrict L (weight k n a) := by
  obtain ⟨rfl, hg⟩ := ht
  unfold middle
  split_ifs with h
  · have hs : size .even n = 2 * n := rfl
    have hp : restrict L (weight .even n ⟨n - 1, by omega⟩) = 0 := by
      rw [weight_of_lt (show n - 1 < n by omega)]
      exact restrict_axis_last ⟨rfl, hg⟩ _ (by simp only; omega)
    have hq : restrict L (weight .even n ⟨n, h⟩) = 0 := by
      have hr : (Fin.rev (⟨n, h⟩ : Fin (size .even n))).val < n := by
        rw [Fin.val_rev]; show size .even n - (n + 1) < n; omega
      rw [weight_of_rev_lt (show ¬ n < n by omega) hr, map_neg,
        restrict_axis_last ⟨rfl, hg⟩ _ (by simp only [Fin.val_rev]; omega), neg_zero]
    by_cases hap : a = ⟨n - 1, by omega⟩
    · subst hap; rw [Equiv.swap_apply_left, hq, hp]
    · by_cases haq : a = ⟨n, h⟩
      · subst haq; rw [Equiv.swap_apply_right, hp, hq]
      · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
  · rfl

open scoped Classical in
/-- For the unitary form, reversing a coordinate negates its restricted weight. -/
theorem restrict_weight_rev (ht : Twist.unitary.Fits L) (a : Fin (size k n)) :
    restrict L (weight k n a.rev) = -restrict L (weight k n a) := by
  obtain ⟨rfl, hg⟩ := ht
  rw [weight_of_lt (show a.rev.val < n from a.rev.2), weight_of_lt (show a.val < n from a.2)]
  funext y
  simp only [Pi.neg_apply, restrict_axis_apply]
  split_ifs with hy
  · obtain ⟨h1, -⟩ := hy
    have h2 := congrFun h1 ⟨a.val, a.2⟩
    rw [hg] at h2
    have e : (⟨a.val, a.2⟩ : Fin n).rev = ⟨a.rev.val, a.rev.2⟩ :=
      Fin.ext (by simp only [Fin.val_rev]; rfl)
    rw [e] at h2; omega
  · simp

theorem middle_symm : (middle k n).symm = middle k n := by
  unfold middle
  split_ifs
  · exact Equiv.symm_swap _ _
  · rfl

/-- The permutation matrix of the middle exchange. -/
def middleUnit : GL (Fin (size k n)) ℂ where
  val := (middle k n).toPEquiv.toMatrix
  inv := (middle k n).toPEquiv.toMatrix
  val_inv := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext a b
    simp [PEquiv.toMatrix_apply, middle_middle, Matrix.one_apply]
  inv_val := by
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext a b
    simp [PEquiv.toMatrix_apply, middle_middle, Matrix.one_apply]

theorem submatrix_middle (X : Mat (size k n)) :
    X.submatrix (middle k n) (middle k n) =
      (middleUnit : GL (Fin (size k n)) ℂ).val * X * (middleUnit⁻¹ : GL (Fin (size k n)) ℂ).val := by
  change _ = (middle k n).toPEquiv.toMatrix * X * (middle k n).toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix,
    middle_symm]
  rfl

theorem blocks_middle (ht : Twist.orthogonal.Fits L) :
    Blocks (fun a => restrict L (weight k n a)) false
      (middleUnit : GL (Fin (size k n)) ℂ).val := by
  intro a b hab
  change (middle k n).toPEquiv.toMatrix a b ≠ 0 at hab
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hab
  subst hab
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (restrict_weight_middle ht a).symm

/-- The alternating antidiagonal matrix as an invertible matrix. -/
def gramUnit (m : ℕ) : GL (Fin m) ℂ where
  val := unitaryGram m
  inv := unitaryGramInv m
  val_inv := unitaryGram_mul_inv m
  inv_val := unitaryGram_inv_mul m

theorem blocks_mul_gram (ht : Twist.unitary.Fits L) {M : Mat (size k n)}
    (hM : Blocks (fun a => restrict L (weight k n a)) false M) :
    Blocks (fun a => restrict L (weight k n a)) true (M * unitaryGram _) := by
  intro a b hab
  rw [Matrix.mul_apply, Finset.sum_eq_single b.rev] at hab
  · have h1 : M a b.rev ≠ 0 := left_ne_zero_of_mul hab
    have h2 := hM a b.rev h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    simp only [↓reduceIte]
    rw [h2, restrict_weight_rev ht]
  · intro c _ hc
    have : ¬ b = c.rev := fun e => hc (by rw [e, Fin.rev_rev])
    simp [unitaryGram, this]
  · simp

end Twists

section Act

variable {k : Kind} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n}
  {t : Twist} {η : G →ₜ* ℂˣ}

/-- Each element acts on matrices through the parameter as conjugation by a
block matrix, composed with negative transpose in the unitary case. -/
theorem adjoint_eq_act (ht : t.Fits L) (φ : Parameter L t η) (g : G) :
    ∃ (U : (Mat (size k n))ˣ) (outer : Bool),
      Blocks (fun a => restrict L (weight k n a)) outer U.val ∧
      ∀ X, adjoint φ g X = act U outer X := by
  by_cases hg : η g = 1
  · exact ⟨φ.toFun g, false, φ.levi g, fun X => by simp [adjoint, act, hg]⟩
  · cases t with
    | split => exact ⟨φ.toFun g, false, φ.levi g, fun X => by simp [adjoint, act, hg, twistLie]⟩
    | orthogonal =>
      refine ⟨φ.toFun g * middleUnit, false,
        blocks_mul _ (φ.levi g) (blocks_middle ht), fun X => ?_⟩
      simp only [adjoint, act, hg, ↓reduceIte, twistLie, submatrix_middle, Bool.false_eq_true,
        mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
    | unitary =>
      refine ⟨φ.toFun g * gramUnit _, true, ?_, fun X => ?_⟩
      · rw [Units.val_mul]; exact blocks_mul_gram ht (φ.levi g)
      · simp only [adjoint, act, hg, ↓reduceIte, twistLie, unitary_eq, mul_inv_rev, Units.val_mul,
          Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
        rfl

end Act

section Diagram

variable {k : Kind} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n}
  {t : Twist} {η : G →ₜ* ℂˣ}

/-- The diagram automorphism of the form on the dual Lie algebra. -/
def lieTwist (ht : t.Fits L) : lie k n →ₗ[ℂ] lie k n where
  toFun x := ⟨twistLie t x.val, twistLie_mem ht x.2⟩
  map_add' x y := Subtype.ext (twistLie_add t x.val y.val)
  map_smul' c x := Subtype.ext (twistLie_smul t c x.val)

theorem lieTwist_lieTwist (ht : t.Fits L) (x : lie k n) : lieTwist ht (lieTwist ht x) = x :=
  Subtype.ext (twistLie_twistLie t x.val)

theorem twistIf_val (ht : t.Fits L) (c : Prop) [Decidable c] (x : lie k n) :
    ((if c then LinearMap.id else lieTwist ht) x).val = if c then x.val else twistLie t x.val := by
  split_ifs <;> rfl

/-- The action of the Weil group on the dual Lie algebra through the diagram
automorphism, where the form character is nontrivial. -/
def diagramRep (hη : η ^ 2 = 1) (ht : t.Fits L) : Representation ℂ G (lie k n) where
  toFun g := if η g = 1 then LinearMap.id else lieTwist ht
  map_one' := by simp only [map_one, ↓reduceIte]; rfl
  map_mul' g h := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp only [Module.End.mul_apply, twistIf_val]
    exact twistIf_mul hη g h x.val

theorem diagramRep_apply (hη : η ^ 2 = 1) (ht : t.Fits L) (g : G) (x : lie k n) :
    (diagramRep hη ht g x).val = if η g = 1 then x.val else twistLie t x.val :=
  twistIf_val ht _ x

theorem diagramRep_of (hη : η ^ 2 = 1) (ht : t.Fits L) {g : G} (hg : η g = 1) :
    diagramRep hη ht g = 1 := by
  simp only [diagramRep, MonoidHom.coe_mk, OneHom.coe_mk, hg, ↓reduceIte]; rfl

/-- The diagram automorphism preserves the restricted weight supports. -/
theorem supported_twistLie (ht : t.Fits L) {β : Weight n} {X : Mat (size k n)}
    (hX : Supported (fun a => restrict L (weight k n a)) β X) :
    Supported (fun a => restrict L (weight k n a)) β (twistLie t X) := by
  intro i j hij
  cases t with
  | split => exact hX i j hij
  | orthogonal =>
    have h := hX _ _ hij
    simp only at h ⊢
    rwa [restrict_weight_middle ht, restrict_weight_middle ht] at h
  | unitary =>
    have hij' : X j.rev i.rev ≠ 0 := by
      intro h0; apply hij
      change PinnedRoot.unitary X i j = 0
      simp [PinnedRoot.unitary, h0]
    have h := hX _ _ hij'
    simp only at h ⊢
    rw [restrict_weight_rev ht, restrict_weight_rev ht] at h
    rw [← h]; abel

/-- The pair with zero monodromy carried by the adjoint representation. -/
abbrev adjointPair (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :=
  WeilDeligneRepresentation.zeroMonodromy (1 : G →* ℂˣ) (adjointLift hη ht φ).val

/-- The matrices of the elements of the adjoint pair. -/
abbrev adjointRead (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    adjointPair hη ht φ →ₗ[ℂ] Mat (size k n) :=
  (lie k n).subtype ∘ₗ (adjointLiftEquiv hη ht φ).toLinearMap

theorem adjointRead_apply (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η)
    (x : adjointPair hη ht φ) : adjointRead hη ht φ x = (adjointLiftEquiv hη ht φ x).val := rfl

theorem adjointRead_rep (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) (g : G)
    (x : adjointPair hη ht φ) :
    adjointRead hη ht φ ((adjointPair hη ht φ).representation g x) =
      adjoint φ g (adjointRead hη ht φ x) :=
  adjointLiftEquiv_apply hη ht φ g x

/-- The adjoint pair is an ambient matrix realization in the sense of
`MatrixWeight.Adjoint`. -/
theorem adjointPair_adjoint (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    Adjoint (adjointPair hη ht φ) (adjointRead hη ht φ) (fun a => restrict L (weight k n a)) where
  injective := Subtype.val_injective.comp (adjointLiftEquiv hη ht φ).injective
  star x := ⟨(adjointLiftEquiv hη ht φ).symm ⟨(adjointRead hη ht φ x)ᴴ,
      conjTranspose_mem (adjointLiftEquiv hη ht φ x).2⟩, by
    show ((adjointLiftEquiv hη ht φ) ((adjointLiftEquiv hη ht φ).symm _)).val = _
    rw [LinearEquiv.apply_symm_apply]⟩
  group g := by
    obtain ⟨U, outer, hU, hact⟩ := adjoint_eq_act ht φ g
    exact ⟨U, outer, hU, fun x => by rw [adjointRead_rep, hact]⟩
  mono := ⟨0, fun _ _ h => absurd rfl h, fun x => by
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_zero]
    exact map_zero _⟩

/-- The diagram action on the adjoint pair. -/
def adjointDiagram (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) :
    ClassicalMatrix.Diagram L (adjointRead hη ht φ) (weight k n) η where
  ρ := diagramRep hη ht
  kernel g hg := diagramRep_of hη ht hg
  stable β g x hx := by
    have key : ∀ y : lie k n, Supported (fun a => restrict L (weight k n a)) β y.val →
        Supported (fun a => restrict L (weight k n a)) β (diagramRep hη ht g y).val := by
      intro y hy
      rw [diagramRep_apply]
      split_ifs
      · exact hy
      · exact supported_twistLie ht hy
    exact key x hx

theorem adjointDiagram_apply (hη : η ^ 2 = 1) (ht : t.Fits L) (φ : Parameter L t η) (g : G)
    (x : adjointPair hη ht φ) :
    adjointRead hη ht φ ((adjointDiagram hη ht φ).ρ g x) =
      if η g = 1 then adjointRead hη ht φ x else twistLie t (adjointRead hη ht φ x) :=
  diagramRep_apply hη ht g x

end Diagram

section Torus

variable {k : Kind} {n : ℕ}

theorem le_size (k : Kind) (n : ℕ) : n ≤ size k n := by
  cases k <;> simp [size, Kind.dual, Kind.dim] <;> omega

/-- The coordinate of the standard representation of weight `axis i`. -/
def low (i : Fin n) : Fin (size k n) := ⟨i.val, lt_of_lt_of_le i.2 (le_size k n)⟩

theorem diag_ne_zero {m : ℕ} {U : GL (Fin m) ℂ} (htri : U.val.IsUpperTriangular) (a : Fin m) :
    U.val a a ≠ 0 := by
  have hdet : U.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit).ne_zero
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff] at hdet
  exact hdet a (Finset.mem_univ a)

/-- The diagonal entries of a triangular element of the dual group at opposite
coordinates are inverse to each other. -/
theorem diag_mul_diag_rev (hk : k ≠ .linear) {U : GL (Fin (size k n)) ℂ} (hU : U ∈ group k n)
    (htri : U.val.IsUpperTriangular) (a : Fin (size k n)) :
    U.val a a * U.val a.rev a.rev = 1 := by
  have h1 := congrFun (congrFun (hU hk).1 a) a.rev
  have e1 : ∀ d, (U.valᵀ * gram k n) a d = U.val d.rev a * gramSign k n d.rev := by
    intro d
    rw [Matrix.mul_apply, Finset.sum_eq_single d.rev]
    · simp only [Matrix.transpose_apply, gram_apply, Fin.rev_rev, ↓reduceIte]
    · intro c _ hc
      have : ¬ d = c.rev := fun e => hc (by rw [e, Fin.rev_rev])
      simp only [gram_apply, this, ↓reduceIte, mul_zero]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single a.rev] at h1
  · rw [e1, Fin.rev_rev] at h1
    simp only [gram_apply, ↓reduceIte] at h1
    have : gramSign k n a * (U.val a a * U.val a.rev a.rev) = gramSign k n a * 1 := by
      linear_combination h1
    exact mul_left_cancel₀ (gramSign_ne_zero a) this
  · intro d _ hd
    rw [e1]
    rcases lt_trichotomy d.rev a with h | h | h
    · have h' : a.rev < d := by
        rw [Fin.lt_def] at h ⊢; simp only [Fin.val_rev] at h ⊢; omega
      have h0 : U.val d a.rev = 0 := htri h'
      rw [h0, mul_zero]
    · exact absurd (by rw [← h, Fin.rev_rev]) hd
    · have h0 : U.val d.rev a = 0 := htri h
      rw [h0, zero_mul, zero_mul]
  · simp

/-- The middle coordinate of `SO (2n+1)` carries the diagonal entry `1` of a
triangular element of the dual group. -/
theorem diag_mid {U : GL (Fin (size k n)) ℂ} (hU : U ∈ group k n)
    (htri : U.val.IsUpperTriangular) {a : Fin (size k n)} (h₁ : ¬ a.val < n)
    (h₂ : ¬ a.rev.val < n) : U.val a a = 1 := by
  have hk : k ≠ .linear := by
    intro hk; subst hk; exact h₁ a.2
  have hs := size_cases (n := n) hk
  have hr := Fin.val_rev a
  have ha2 := a.2
  have hs' : size k n = 2 * n + 1 := by omega
  have ha : a.val = n := by omega
  have hra : a.rev = a := by ext; omega
  have hdet : U.val.det = 1 := (hU hk).2
  rw [Matrix.det_of_isUpperTriangular htri,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at hdet
  have hrest : ∏ i ∈ Finset.univ.erase a, U.val i i = 1 := by
    refine Finset.prod_involution (fun i _ => i.rev)
      (fun i _ => diag_mul_diag_rev hk hU htri i) ?_ ?_ ?_
    · intro i hi _ heq
      apply (Finset.mem_erase.mp hi).1
      have h3 := congrArg Fin.val heq
      have h4 := Fin.val_rev i
      have h5 := i.2
      ext; omega
    · intro i hi
      refine Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp hi).1 ?_, Finset.mem_univ _⟩
      rw [← hra, ← e, Fin.rev_rev]
    · intro i _; exact Fin.rev_rev i
  rw [hrest, mul_one] at hdet
  exact hdet

/-- The cocharacter pairing against a family of units. -/
def torusOf (d : Fin n → ℂˣ) : Lattice n →+ Additive ℂˣ where
  toFun x := ∑ i, x i • Additive.ofMul (d i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

theorem torusOf_axis (d : Fin n → ℂˣ) (i : Fin n) : torusOf d (axis i) = Additive.ofMul (d i) := by
  simp [torusOf, axis, Pi.single_apply]

theorem torusOf_toMul (d : Fin n → ℂˣ) (x : Lattice n) :
    ((torusOf d x).toMul : ℂ) = ∏ i, (d i : ℂ) ^ x i := by
  simp [torusOf, toMul_sum, toMul_zsmul, Units.coe_prod, Units.val_zpow_eq_zpow_val]

/-- The diagonal entries of a triangular invertible matrix on the axis coordinates. -/
def diagUnit {U : GL (Fin (size k n)) ℂ} (htri : U.val.IsUpperTriangular) (i : Fin n) : ℂˣ :=
  Units.mk0 (U.val (low i) (low i)) (diag_ne_zero htri _)

/-- The diagonal of a triangular element of the dual group is the torus
`torusOf (diagUnit htri)` evaluated on the coordinate weights. -/
theorem diagonal_torus {U : GL (Fin (size k n)) ℂ} (hU : U ∈ group k n)
    (htri : U.val.IsUpperTriangular) (a : Fin (size k n)) :
    U.val a a = ((torusOf (diagUnit htri) (weight k n a)).toMul : ℂ) := by
  by_cases h₁ : a.val < n
  · rw [weight_of_lt h₁, torusOf_axis]
    simp [diagUnit, low]
  · by_cases h₂ : a.rev.val < n
    · have hk : k ≠ .linear := by
        intro hk; subst hk; exact h₁ a.2
      rw [weight_of_rev_lt h₁ h₂, map_neg, torusOf_axis]
      simp only [toMul_neg, toMul_ofMul, Units.val_inv_eq_inv_val, diagUnit, Units.val_mk0, low,
        Fin.eta]
      exact eq_inv_of_mul_eq_one_left (diag_mul_diag_rev hk hU htri a)
    · rw [weight_of_not_lt h₁ h₂, map_zero, diag_mid hU htri h₁ h₂]
      simp

end Torus

section BlockWeights

variable {k : Kind} {n : ℕ}

theorem classSub_one {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ} (ξ : Fin m → T) (γ : T) :
    classSub ξ γ (1 : Mat m) = 1 :=
  Matrix.submatrix_one _ Subtype.val_injective

/-- Conjugation by a block matrix does not change the determinant of a class block. -/
theorem det_classSub_conj {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ} (ξ : Fin m → T)
    {h U : GL (Fin m) ℂ} (hh : Blocks ξ false h.val) (hU : Blocks ξ false U.val) (γ : T) :
    (classSub ξ γ (h * U * h⁻¹).val).det = (classSub ξ γ U.val).det := by
  have e1 : classSub ξ γ (h * U * h⁻¹).val =
      classSub ξ γ h.val * (classSub ξ γ U.val * classSub ξ γ (h⁻¹).val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, classSub_mul ξ hh, classSub_mul ξ hU]
  have e2 : classSub ξ γ h.val * classSub ξ γ (h⁻¹).val = 1 := by
    rw [← classSub_mul ξ hh, ← Units.val_mul, mul_inv_cancel, Units.val_one, classSub_one]
  have e3 := congrArg Matrix.det e2
  rw [Matrix.det_mul, Matrix.det_one] at e3
  rw [e1, Matrix.det_mul, Matrix.det_mul]
  linear_combination (classSub ξ γ U.val).det * e3

/-- A class block of an upper triangular matrix has the product of its diagonal
entries as determinant. -/
theorem det_classSub_triangular {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ}
    (ξ : Fin m → T) {U : Mat m} (htri : U.IsUpperTriangular) (γ : T) :
    (classSub ξ γ U).det = ∏ a : {a // ξ a = γ}, U a a := by
  have h : (classSub ξ γ U).IsUpperTriangular := fun a b hab => htri hab
  rw [Matrix.det_of_isUpperTriangular h]
  rfl

theorem weight_apply (a : Fin (size k n)) (j : Fin n) :
    weight k n a j = (if a = low j then 1 else 0) -
      (if k ≠ .linear ∧ a = (low j).rev then 1 else 0) := by
  have hr := Fin.val_rev a
  have hlr := Fin.val_rev (low (k := k) j)
  have hlow : (low (k := k) j).val = j.val := rfl
  have hj := j.2
  by_cases h₁ : a.val < n
  · rw [weight_of_lt h₁]
    have e2 : ¬ (k ≠ .linear ∧ a = (low j).rev) := by
      rintro ⟨hk, rfl⟩
      have hs := size_cases (n := n) hk
      omega
    simp only [e2, ↓reduceIte, sub_zero, axis, Pi.single_apply]
    by_cases e : a = low j
    · subst e; simp [low]
    · have : ¬ j = (⟨a.val, h₁⟩ : Fin n) := fun e' => e (Fin.ext (by rw [hlow, e']))
      simp [e, this]
  · have e1 : ¬ a = low j := fun e => h₁ (by rw [e, hlow]; exact hj)
    by_cases h₂ : a.rev.val < n
    · have hk : k ≠ .linear := by
        intro hk; subst hk; exact h₁ a.2
      rw [weight_of_rev_lt h₁ h₂]
      simp only [e1, ↓reduceIte, zero_sub, hk, ne_eq, not_false_eq_true, true_and, axis,
        Pi.neg_apply, Pi.single_apply]
      by_cases e : a = (low j).rev
      · subst e; simp [low]
      · have h2' : size k n - (a.val + 1) < n := by rw [← hr]; exact h₂
        have : ¬ j = (⟨size k n - (a.val + 1), h2'⟩ : Fin n) := by
          intro e'
          apply e
          rw [← Fin.rev_rev a]
          congr 1
          exact Fin.ext (by rw [hlow, e', hr])
        simp [e, this]
    · rw [weight_of_not_lt h₁ h₂]
      have e2 : ¬ (k ≠ .linear ∧ a = (low j).rev) := by
        rintro ⟨_, e⟩
        apply h₂
        rw [e, Fin.rev_rev, hlow]; exact hj
      simp [e1, e2]

/-- The sum of the weights of a set of coordinates, read on one axis. -/
theorem sum_weight_apply (S : Finset (Fin (size k n))) (j : Fin n) :
    (∑ a ∈ S, weight k n a) j =
      (if low j ∈ S then 1 else 0) - (if k ≠ .linear ∧ (low j).rev ∈ S then 1 else 0) := by
  rw [Finset.sum_apply]
  simp only [weight_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_boole]
  by_cases hk : k = .linear
  · simp [hk]
  · simp only [hk, ne_eq, not_false_eq_true, true_and]
    simp only [Finset.filter_eq']
    split_ifs <;> simp

theorem restrict_axis_eq_iff (L : Levi k n) (i j : Fin n) :
    restrict L (axis j) = restrict L (axis i) ↔ CentralBlocks.coord L j = CentralBlocks.coord L i := by
  constructor
  · intro h
    funext y
    have := congrFun h y.val
    simp only [restrict_axis_apply, y.2, ↓reduceIte] at this
    exact this
  · intro h
    funext y
    simp only [restrict_axis_apply]
    split_ifs with hy
    · exact congrFun h ⟨y, hy⟩
    · rfl

theorem restrict_neg_axis_eq_iff (L : Levi k n) (i j : Fin n) :
    restrict L (-axis j) = restrict L (axis i) ↔
      CentralBlocks.coord L j = -CentralBlocks.coord L i := by
  rw [map_neg, neg_eq_iff_eq_neg, ← map_neg]
  constructor
  · intro h
    funext y
    have := congrFun h y.val
    simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, y.2, ↓reduceIte, axis,
      single_dotProduct, one_mul, neg_dotProduct] at this
    simp only [CentralBlocks.coord, Pi.neg_apply]
    exact this
  · intro h
    funext y
    simp only [restrict, AddMonoidHom.coe_mk, ZeroHom.coe_mk, axis, single_dotProduct, one_mul,
      neg_dotProduct]
    split_ifs with hy
    · have := congrFun h ⟨y, hy⟩
      simp only [CentralBlocks.coord, Pi.neg_apply] at this
      exact this
    · rfl

/-- For a split linear Levi, no axis restricts to the negative of another. -/
theorem coord_ne_neg_of_linear {L : Levi .linear n} (ht : Twist.split.Fits L) (i j : Fin n) :
    CentralBlocks.coord L j ≠ -CentralBlocks.coord L i := by
  intro h
  have hmem : (fun _ => (1 : ℤ)) ∈ L.splitCenter := by
    refine ⟨ht _, fun r hr => ?_⟩
    simp only [Levi.pos, Finset.mem_filter, positive, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    obtain ⟨⟨p, _, rfl⟩, _⟩ := hr
    simp [axis, sub_dotProduct, single_dotProduct]
  have := congrFun h ⟨_, hmem⟩
  simp only [CentralBlocks.coord, Pi.neg_apply] at this
  omega

/-- Outside the unitary case, the signed block cocharacter is the sum of the
weights of the coordinates of the block. -/
theorem sum_weight_block {L : Levi k n} {t : Twist} (ht : t.Fits L) (htu : t ≠ .unitary)
    (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => restrict L (weight k n a) = restrict L (axis i)),
      weight k n a = CentralBlocks.block L i := by
  funext j
  rw [sum_weight_apply]
  simp only [CentralBlocks.block, Finset.mem_filter, Finset.mem_univ, true_and]
  have hl : restrict L (weight k n (low j)) = restrict L (axis j) := by
    rw [weight_of_lt (show (low (k := k) j).val < n from j.2)]; rfl
  rw [hl, restrict_axis_eq_iff]
  congr 1
  by_cases hk : k = .linear
  · subst hk
    have hs : t = .split := by
      cases t with
      | split => rfl
      | orthogonal => exact absurd ht.1 (by simp)
      | unitary => exact absurd rfl htu
    subst hs
    simp [coord_ne_neg_of_linear ht i j]
  · rw [weight_rev hk,
      show weight k n (low j) = axis j from weight_of_lt (show (low (k := k) j).val < n from j.2)]
    simp only [hk, ne_eq, not_false_eq_true, true_and]
    rw [restrict_neg_axis_eq_iff]

/-- For linear Levis, the signed block cocharacter is the difference of the
weight sums of the block and of the opposite block. -/
theorem sum_weight_block_linear (L : Levi .linear n) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => restrict L (weight .linear n a) = restrict L (axis i)),
        weight .linear n a -
      ∑ a ∈ Finset.univ.filter
        (fun a => restrict L (weight .linear n a) = restrict L (-axis i)), weight .linear n a =
      CentralBlocks.block L i := by
  funext j
  rw [Pi.sub_apply, sum_weight_apply, sum_weight_apply]
  simp only [CentralBlocks.block, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    not_true_eq_false, false_and, ↓reduceIte, sub_zero]
  have hl : restrict L (weight .linear n (low j)) = restrict L (axis j) := by
    rw [weight_of_lt (show (low (k := .linear) j).val < n from j.2)]; rfl
  rw [hl, restrict_axis_eq_iff]
  congr 1
  have : restrict L (axis j) = restrict L (-axis i) ↔
      CentralBlocks.coord L j = -CentralBlocks.coord L i := by
    rw [← restrict_neg_axis_eq_iff L i j, map_neg, map_neg]
    constructor
    · intro h; rw [h, neg_neg]
    · intro h; rw [← h, neg_neg]
  simp only [this]

end BlockWeights

section MatrixLift

variable {H : Type} [Group H] [TopologicalSpace H] {β : Type} [Fintype β] [DecidableEq β]

/-- The representation on functions on a finite type given by a multiplicative
family of matrices acting on column vectors. -/
def matrixRep (M : H → Matrix β β ℂ) (h1 : M 1 = 1) (hmul : ∀ x y, M (x * y) = M x * M y) :
    Representation ℂ H (β → ℂ) where
  toFun x := Matrix.toLin' (M x)
  map_one' := by rw [h1, Matrix.toLin'_one]; rfl
  map_mul' x y := by rw [hmul, Matrix.toLin'_mul]; rfl

theorem matrixRep_isContinuous (M : H → Matrix β β ℂ) (h1 : M 1 = 1)
    (hmul : ∀ x y, M (x * y) = M x * M y) (hc : Continuous M) :
    (FiniteRepresentation.of (matrixRep M h1 hmul)).IsContinuous :=
  isContinuous_of_orbits _ fun v => by
    change Continuous fun x => Matrix.toLin' (M x) v
    simp only [Matrix.toLin'_apply]
    exact hc.matrix_mulVec continuous_const

/-- The continuous representation given by a continuous multiplicative family of
matrices. -/
def matrixLift (M : H → Matrix β β ℂ) (h1 : M 1 = 1) (hmul : ∀ x y, M (x * y) = M x * M y)
    (hc : Continuous M) : ArchimedeanLift.Continuous H :=
  ⟨FiniteRepresentation.of (matrixRep M h1 hmul), matrixRep_isContinuous M h1 hmul hc⟩

theorem matrixLift_apply (M : H → Matrix β β ℂ) (h1 : M 1 = 1)
    (hmul : ∀ x y, M (x * y) = M x * M y) (hc : Continuous M) (x : H) (v : β → ℂ) :
    (matrixLift M h1 hmul hc).val.representation x v = (M x).mulVec v :=
  Matrix.toLin'_apply _ _

theorem matrixLift_det (M : H → Matrix β β ℂ) (h1 : M 1 = 1)
    (hmul : ∀ x y, M (x * y) = M x * M y) (hc : Continuous M) (x : H) :
    (((matrixLift M h1 hmul hc).val.determinantCharacter x : ℂˣ) : ℂ) = (M x).det := by
  rw [FiniteRepresentation.determinantCharacter_apply]
  exact LinearMap.det_toLin' (M x)

end MatrixLift

section BlockDet

variable {k : Kind} {n : ℕ} {L : Levi k n}

theorem restrict_axis_ne_zero {i : Fin n} (hi : CentralBlocks.coord L i ≠ 0) :
    restrict L (axis i) ≠ 0 := by
  intro h
  apply hi
  funext y
  have := congrFun h y.val
  simp only [restrict_axis_apply, y.2, ↓reduceIte] at this
  exact this

/-- For the nonsplit even orthogonal form, the middle exchange fixes the
coordinates of nonzero restricted weight. -/
theorem middle_eq_self (ht : Twist.orthogonal.Fits L) {a : Fin (size k n)}
    (ha : restrict L (weight k n a) ≠ 0) : middle k n a = a := by
  obtain ⟨rfl, hg⟩ := ht
  unfold middle
  split_ifs with h
  · have hs : size .even n = 2 * n := rfl
    apply Equiv.swap_apply_of_ne_of_ne
    · rintro rfl
      apply ha
      rw [weight_of_lt (show n - 1 < n by omega)]
      exact restrict_axis_last ⟨rfl, hg⟩ _ (by simp only; omega)
    · rintro rfl
      apply ha
      have hr : (Fin.rev (⟨n, h⟩ : Fin (size .even n))).val < n := by
        rw [Fin.val_rev]; show size .even n - (n + 1) < n; omega
      rw [weight_of_rev_lt (show ¬ n < n by omega) hr, map_neg,
        restrict_axis_last ⟨rfl, hg⟩ _ (by simp only [Fin.val_rev]; omega), neg_zero]
  · rfl

/-- Outside the unitary case, the diagram automorphism does not change the
block of a nonzero class. -/
theorem classSub_twistGroup {t : Twist} (ht : t.Fits L) (htu : t ≠ .unitary) {γ : Weight n}
    (hγ : γ ≠ 0) (g : GL (Fin (size k n)) ℂ) :
    classSub (fun a => restrict L (weight k n a)) γ (twistGroup t g) =
      classSub (fun a => restrict L (weight k n a)) γ g.val := by
  cases t with
  | split => rfl
  | unitary => exact absurd rfl htu
  | orthogonal =>
    ext a b
    have ha : middle k n a.val = a.val := middle_eq_self ht (by rw [a.2]; exact hγ)
    have hb : middle k n b.val = b.val := middle_eq_self ht (by rw [b.2]; exact hγ)
    simp only [twistGroup, Matrix.submatrix_apply, ha, hb]

theorem twistGroup_unitary_apply (g : GL (Fin (size k n)) ℂ) (a b : Fin (size k n)) :
    twistGroup .unitary g a b = (-1 : ℂ) ^ a.val * (g⁻¹).val b.rev a.rev * (-1 : ℂ) ^ b.val := by
  rw [twistGroup_unitary]
  simp only [unitaryGramInv, unitaryGram, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, Matrix.transpose_apply]
  rw [Finset.sum_eq_single b.rev]
  · rw [Finset.sum_eq_single a.rev]
    · simp only [Fin.rev_rev, ite_true]
      linear_combination (-1 : ℂ) ^ a.val * (g⁻¹).val b.rev a.rev * neg_one_pow_rev b
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro d _ hd
    have : ¬ b = d.rev := fun h => hd (by rw [h, Fin.rev_rev])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For the unitary form, the block of a class of the diagram automorphism of `g`
has the determinant of the block of `g⁻¹` on the opposite class. -/
theorem det_classSub_twist_unitary (ht : Twist.unitary.Fits L) (g : GL (Fin (size k n)) ℂ)
    (γ : Weight n) :
    (classSub (fun a => restrict L (weight k n a)) γ (twistGroup .unitary g)).det =
      (classSub (fun a => restrict L (weight k n a)) (-γ) (g⁻¹).val).det := by
  let e : {a // restrict L (weight k n a) = γ} ≃ {a // restrict L (weight k n a) = -γ} :=
    { toFun := fun a => ⟨a.val.rev, by rw [restrict_weight_rev ht, a.2]⟩
      invFun := fun b => ⟨b.val.rev, by rw [restrict_weight_rev ht, b.2, neg_neg]⟩
      left_inv := fun a => Subtype.ext (Fin.rev_rev _)
      right_inv := fun b => Subtype.ext (Fin.rev_rev _) }
  let s : {a // restrict L (weight k n a) = γ} → ℂ := fun a => (-1 : ℂ) ^ a.val.val
  have key : classSub (fun a => restrict L (weight k n a)) γ (twistGroup .unitary g) =
      Matrix.diagonal s *
        ((classSub (fun a => restrict L (weight k n a)) (-γ) (g⁻¹).val)ᵀ.submatrix e e) *
        Matrix.diagonal s := by
    ext a b
    simp only [classSub, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.submatrix_apply,
      Matrix.transpose_apply, twistGroup_unitary_apply]
    rfl
  rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_transpose,
    Matrix.det_diagonal]
  have hs : (∏ a, s a) * ∏ a, s a = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => neg_one_pow_sq _
  linear_combination
    (classSub (fun a => restrict L (weight k n a)) (-γ) (g⁻¹).val).det * hs

/-- The determinants of the blocks of `g` and `g⁻¹` on a class are inverse. -/
theorem det_classSub_inv {T : Type} [AddCommGroup T] [DecidableEq T] {m : ℕ} (ξ : Fin m → T)
    {g : GL (Fin m) ℂ} (hg : Blocks ξ false g.val) (γ : T) :
    (classSub ξ γ (g⁻¹).val).det * (classSub ξ γ g.val).det = 1 := by
  rw [← Matrix.det_mul, ← classSub_mul ξ (blocks_inv ξ hg), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, classSub_one, Matrix.det_one]

/-- The product of the diagonal entries of a triangular element of the dual group
on a class is the torus on the sum of the weights of the class. -/
theorem prod_diag_class {U : GL (Fin (size k n)) ℂ} (hU : U ∈ group k n)
    (htri : U.val.IsUpperTriangular) (γ : Weight n) :
    ∏ a : {a // restrict L (weight k n a) = γ}, U.val a a =
      ((torusOf (diagUnit htri)
        (∑ a ∈ Finset.univ.filter (fun a => restrict L (weight k n a) = γ), weight k n a)).toMul
        : ℂ) := by
  rw [map_sum, toMul_sum, Units.coe_prod]
  rw [Finset.prod_subtype (Finset.univ.filter (fun a => restrict L (weight k n a) = γ))
    (p := fun a => restrict L (weight k n a) = γ) (fun a => by simp)]
  exact Finset.prod_congr rfl fun a _ => diagonal_torus hU htri a

end BlockDet

section BlockClauses

variable {k : Kind} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G] {L : Levi k n}
  {t : Twist} {η : G →ₜ* ℂˣ}

theorem blockMatrix_continuous (φ : Parameter L t η) (i : Fin n) :
    Continuous (φ.blockMatrix i) :=
  (Units.continuous_val.comp φ.continuous).matrix_submatrix _ _

theorem blockMatrix_one (φ : Parameter L t η) (i : Fin n) : φ.blockMatrix i 1 = 1 := by
  change classSub (fun a => restrict L (weight k n a)) (restrict L (axis i)) (φ.toFun 1).val = 1
  rw [φ.toFun_one, Units.val_one, classSub_one]

/-- Outside the unitary case, the blocks of nonzero classes are multiplicative. -/
theorem blockMatrix_mul (ht : t.Fits L) (htu : t ≠ .unitary) (φ : Parameter L t η) {i : Fin n}
    (hi : CentralBlocks.coord L i ≠ 0) (g h : G) :
    φ.blockMatrix i (g * h) = φ.blockMatrix i g * φ.blockMatrix i h := by
  change classSub (fun a => restrict L (weight k n a)) (restrict L (axis i))
    (φ.toFun (g * h)).val = _
  rw [φ.cocycle g h, classSub_mul _ (φ.levi g)]
  congr 1
  split_ifs
  · rfl
  · exact classSub_twistGroup ht htu (restrict_axis_ne_zero hi) _

/-- Where the form character is trivial, the blocks are multiplicative. -/
theorem blockMatrix_mul_of (φ : Parameter L t η) (i : Fin n) {g : G} (hg : η g = 1) (h : G) :
    φ.blockMatrix i (g * h) = φ.blockMatrix i g * φ.blockMatrix i h := by
  change classSub (fun a => restrict L (weight k n a)) (restrict L (axis i))
    (φ.toFun (g * h)).val = _
  rw [φ.cocycle g h, classSub_mul _ (φ.levi g)]
  simp only [hg, ↓reduceIte]
  rfl

theorem conj_mem_group {h U : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n) (hU : U ∈ group k n) :
    h⁻¹ * U * h ∈ group k n :=
  mul_mem (mul_mem (inv_mem hh) hU) hh

theorem blocks_conj {h U : GL (Fin (size k n)) ℂ}
    (hh : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (hU : Blocks (fun a => restrict L (weight k n a)) false U.val) :
    Blocks (fun a => restrict L (weight k n a)) false (h⁻¹ * U * h).val := by
  rw [Units.val_mul, Units.val_mul]
  exact blocks_mul _ (blocks_mul _ (blocks_inv _ hh) hU) hh

/-- The determinant of the block of the parameter at `w` on a class is the torus
of the triangularized parameter on the sum of the weights of the class. -/
theorem det_blockClass (φ : Parameter L t η) (w : G) {h : GL (Fin (size k n)) ℂ}
    (hh : h ∈ group k n) (hb : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (htri : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular) (γ : Weight n) :
    (classSub (fun a => restrict L (weight k n a)) γ (φ.toFun w).val).det =
      ((torusOf (diagUnit htri)
        (∑ a ∈ Finset.univ.filter (fun a => restrict L (weight k n a) = γ), weight k n a)).toMul
        : ℂ) := by
  have hw : φ.toFun w = h * (h⁻¹ * φ.toFun w * h) * h⁻¹ := by group
  have e1 : (classSub (fun a => restrict L (weight k n a)) γ (φ.toFun w).val).det =
      (classSub (fun a => restrict L (weight k n a)) γ (h⁻¹ * φ.toFun w * h).val).det := by
    conv_lhs => rw [hw]
    exact det_classSub_conj _ hb (blocks_conj hb (φ.levi w)) γ
  rw [e1]
  exact (det_classSub_triangular _ htri γ).trans (prod_diag_class (conj_mem_group hh (φ.dual w)) htri γ)

/-- Outside the unitary case, the block of a nonzero class is a continuous
representation whose determinant at `w` is the torus on the signed block. -/
theorem block_clause (ht : t.Fits L) (htu : t ≠ .unitary) (φ : Parameter L t η) (w : G)
    {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (htri : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular) (i : Fin n)
    (hi : CentralBlocks.coord L i ≠ 0) :
    ∃ (B : ArchimedeanLift.Continuous G) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
      (∀ g v, e (B.val.representation g v) = (φ.blockMatrix i g).mulVec (e v)) ∧
      (torusOf (diagUnit htri) (CentralBlocks.block L i)).toMul =
        B.val.determinantCharacter w := by
  have h1 := blockMatrix_one φ i
  have hmul := blockMatrix_mul ht htu φ hi
  have hc := blockMatrix_continuous φ i
  refine ⟨matrixLift (φ.blockMatrix i) h1 hmul hc, LinearEquiv.refl _ _,
    fun g v => matrixLift_apply (φ.blockMatrix i) h1 hmul hc g v, ?_⟩
  apply Units.ext
  rw [matrixLift_det]
  change _ = (classSub (fun a => restrict L (weight k n a)) (restrict L (axis i))
    (φ.toFun w).val).det
  rw [det_blockClass φ w hh hb htri, sum_weight_block ht htu i]

/-- In the unitary case, the block of a class restricted to a subgroup on which
the form character is trivial is a continuous representation whose determinant
at a preimage of `w * w` is the torus on the signed block. -/
theorem block_clause_unitary (ht : Twist.unitary.Fits L) (φ : Parameter L .unitary η) (w : G)
    (hw : η w ≠ 1) {h : GL (Fin (size k n)) ℂ} (hh : h ∈ group k n)
    (hb : Blocks (fun a => restrict L (weight k n a)) false h.val)
    (htri : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular) (i : Fin n)
    {H : Type} [Group H] [TopologicalSpace H] (j : H →ₜ* G) (hj : ∀ x, η (j x) = 1)
    (u : H) (hu : j u = w * w) :
    ∃ (B : ArchimedeanLift.Continuous H) (e : B.val ≃ₗ[ℂ] (Block L i → ℂ)),
      (∀ x v, e (B.val.representation x v) = (φ.blockMatrix i (j x)).mulVec (e v)) ∧
      (torusOf (diagUnit htri) (CentralBlocks.block L i)).toMul =
        B.val.determinantCharacter u := by
  have h1 : φ.blockMatrix i (j 1) = 1 := by rw [_root_.map_one, blockMatrix_one]
  have hmul : ∀ x y, φ.blockMatrix i (j (x * y)) = φ.blockMatrix i (j x) * φ.blockMatrix i (j y) :=
    fun x y => by rw [_root_.map_mul, blockMatrix_mul_of φ i (hj x)]
  have hc : Continuous fun x => φ.blockMatrix i (j x) :=
    (blockMatrix_continuous φ i).comp j.continuous
  refine ⟨matrixLift (fun x => φ.blockMatrix i (j x)) h1 hmul hc, LinearEquiv.refl _ _,
    fun x v => matrixLift_apply (fun x => φ.blockMatrix i (j x)) h1 hmul hc x v, ?_⟩
  apply Units.ext
  rw [matrixLift_det]
  change _ = (classSub (fun a => restrict L (weight k n a)) (restrict L (axis i))
    (φ.toFun (j u)).val).det
  obtain ⟨hk, -⟩ := id ht
  subst hk
  have hneg : restrict L (-axis i) = -restrict L (axis i) := map_neg _ _
  have hinv := det_classSub_inv (fun a => restrict L (weight .linear n a)) (φ.levi w)
    (-restrict L (axis i))
  have hww : (φ.toFun (w * w)).val = (φ.toFun w).val * twistGroup .unitary (φ.toFun w) := by
    rw [φ.cocycle w w]; simp only [hw, ↓reduceIte]
  rw [hu, hww, classSub_mul _ (φ.levi w), Matrix.det_mul,
    det_classSub_twist_unitary ht, ← sum_weight_block_linear L i, map_sub, toMul_sub,
    Units.val_div_eq_div_val, ← det_blockClass φ w hh hb htri, ← det_blockClass φ w hh hb htri,
    hneg, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hinv]

end BlockClauses

end ClassicalAdjoint

end Langlands.Endoscopy.GenericIntertwining

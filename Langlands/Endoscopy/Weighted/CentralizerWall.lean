import Langlands.Endoscopy.Weighted.CentralizerRealization

/-! # Regular and wall cocharacters of a realized subtorus space

Linear algebra of the chambers of the subtorus space `𝔞 = span {vector (ν ≫ f)}` of a root
realization: every chamber contains the vector of a regular cocharacter, two chambers adjacent
along `v` have a cocharacter in their common wall, and a vector orthogonal to the roots that
vanish on a Levi space lies in that space. -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily

universe u w'

section Linear

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On `a`, a root and its restriction to `a` have the same inner products. -/
theorem inner_restrictedRoot_of_mem {a : Submodule ℝ E} (α : E) {x : E} (hx : x ∈ a) :
    ⟪(restrictedRoot a α : E), x⟫ = ⟪α, x⟫ := by
  have h := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := a) ⟨x, hx⟩ α
  rw [Submodule.coe_inner] at h
  exact h

/-- A root with zero restriction to `a` vanishes on `a`. -/
theorem inner_eq_zero_of_restrictedRoot_eq_zero {a : Submodule ℝ E} {α : E}
    (hα : restrictedRoot a α = 0) {x : E} (hx : x ∈ a) : ⟪α, x⟫ = 0 := by
  rw [← inner_restrictedRoot_of_mem α hx, hα]
  simp

omit [FiniteDimensional ℝ E] in
/-- A vector orthogonal to every root that vanishes on a Levi space lies in that space. -/
theorem mem_of_isLeviSpace {R : Finset E} {a : Submodule ℝ E} (ha : IsLeviSpace R a) {q : E}
    (hq : ∀ β ∈ R, (∀ x ∈ a, ⟪β, x⟫ = 0) → ⟪β, q⟫ = 0) : q ∈ a := by
  obtain ⟨h₀, rfl⟩ := ha
  simp only [leviSpaceOf, Submodule.mem_iInf]
  intro β hβ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  refine hq β (Finset.mem_filter.1 hβ).1 fun x hx => ?_
  simp only [leviSpaceOf, Submodule.mem_iInf] at hx
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hx β hβ)

/-- If `q` is orthogonal to the roots vanishing on a Levi space `a` and to a root `α`, it is
orthogonal to the restriction of `α` to `a`. -/
theorem inner_restrictedRoot_eq_zero_of_isLeviSpace {R : Finset E} {a : Submodule ℝ E}
    (ha : IsLeviSpace R a) {q α : E}
    (hq : ∀ β ∈ R, (∀ x ∈ a, ⟪β, x⟫ = 0) → ⟪β, q⟫ = 0) (hα : ⟪α, q⟫ = 0) :
    ⟪(restrictedRoot a α : E), q⟫ = 0 := by
  rw [inner_restrictedRoot_of_mem α (mem_of_isLeviSpace ha hq), hα]

end Linear

namespace RootRealization

variable {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The vectors of the cocharacters of `A` through `f`, as an additive map. -/
def subtorusVectorHom (f : A ⟶ A₀) : cocharacterLattice A →+ E where
  toFun ν := Rr.vector (ν ≫ f)
  map_zero' := by simp [vector]
  map_add' ν ν' := by simp [vector, Preadditive.add_comp, TensorProduct.tmul_add]

theorem subtorusVectorHom_apply (f : A ⟶ A₀) (ν : cocharacterLattice A) :
    Rr.subtorusVectorHom f ν = Rr.vector (ν ≫ f) := rfl

/-- The inner product of a root of the realization with the vector of a cocharacter is an
integer. -/
theorem exists_int_inner_vector {α : E} (hα : α ∈ R) (μ : cocharacterLattice A₀) :
    ∃ z : ℤ, ⟪α, Rr.vector μ⟫ = z := by
  rcases (Rr.roots α).1 hα with hpad | ⟨-, χ, -, hχ⟩
  · refine ⟨0, ?_⟩
    have hperp : α ∈ Rr.spaceᗮ := by
      rw [← Rr.padSpan]
      exact Submodule.subset_span hpad
    have h0 := (Submodule.mem_orthogonal' _ α).1 hperp _ (Rr.equiv (1 ⊗ₜ μ)).2
    simp only [vector]
    rw [h0]
    simp
  · exact ⟨_, hχ μ⟩

variable [FiniteDimensional ℝ E]

/-- Every chamber of the subtorus space contains the vector of a regular cocharacter. -/
theorem exists_regular_cocharacter (f : A ⟶ A₀) {S : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) :
    ∃ ν : cocharacterLattice A, IsRegular R (Rr.subtorusSpace f) (Rr.vector (ν ≫ f)) ∧
      posSet R (Rr.vector (ν ≫ f)) = S := by
  classical
  obtain ⟨-, h, hreg, rfl⟩ := Finset.mem_filter.1 hS
  set a := Rr.subtorusSpace f with ha_def
  -- a finite family of cocharacter vectors spanning `h`
  obtain ⟨T, hTsub, hT⟩ := Submodule.mem_span_finite_of_mem_span hreg.1
  have hTν : ∀ x ∈ T, ∃ ν : cocharacterLattice A, Rr.vector (ν ≫ f) = x := by
    intro x hx
    obtain ⟨ν, hν⟩ := hTsub hx
    exact ⟨ν, hν⟩
  choose ν hν using hTν
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hT
  -- the open set of points with the signs of `h`
  let O : Set E := ⋂ α ∈ R, {y | restrictedRoot a α ≠ 0 → 0 < ⟪α, h⟫ * ⟪α, y⟫}
  have hO : IsOpen O := by
    refine isOpen_biInter_finset fun α _ => ?_
    by_cases hα : restrictedRoot a α = 0
    · simp [hα]
    · simp only [ne_eq, hα, not_false_eq_true, forall_const]
      exact isOpen_lt continuous_const (continuous_const.mul (continuous_const.inner continuous_id))
  have hhO : h ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
    intro α hα hr
    exact mul_self_pos.2 (hreg.2 α hα hr)
  let Φ : (T → ℝ) → E := fun c => ∑ x : T, c x • (x : E)
  have hΦ : Continuous Φ := by
    refine continuous_finsetSum _ fun x _ => ?_
    exact (continuous_apply x).smul continuous_const
  have hΦc : Φ (fun x => c x) = h := by
    simp only [Φ]
    rw [← hc, ← Finset.sum_coe_sort T]
  have hdense : DenseRange (fun q : T → ℚ => fun x => (q x : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hdense.exists_mem_open (hO.preimage hΦ) ⟨_, (hΦc ▸ hhO : Φ _ ∈ O)⟩
  -- clear denominators
  let D : ℕ := ∏ x : T, (q x).den
  have hD : 0 < D := Finset.prod_pos fun x _ => (q x).den_pos
  let k : T → ℤ := fun x => (q x).num * ∏ y ∈ Finset.univ.erase x, ((q y).den : ℤ)
  have hk : ∀ x, ((D : ℝ) * (q x : ℝ)) = (k x : ℝ) := by
    intro x
    have h1 : (q x : ℚ) * D = k x := by
      simp only [D, k]
      rw [← Finset.mul_prod_erase Finset.univ (fun y => (q y).den) (Finset.mem_univ x)]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    have h2 : ((q x * D : ℚ) : ℝ) = ((k x : ℚ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  let ν₀ : cocharacterLattice A := ∑ x : T, k x • ν x.1 x.2
  have hν₀ : Rr.vector (ν₀ ≫ f) = (D : ℝ) • Φ (fun x => (q x : ℝ)) := by
    rw [← Rr.subtorusVectorHom_apply, map_sum]
    simp only [Φ, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, Rr.subtorusVectorHom_apply, hν, hk x, Int.cast_smul_eq_zsmul ℝ]
  have hsign : ∀ α ∈ R, restrictedRoot a α ≠ 0 →
      0 < ⟪α, h⟫ * ⟪α, Rr.vector (ν₀ ≫ f)⟫ := by
    intro α hα hr
    have hq' : Φ (fun x => (q x : ℝ)) ∈ O := hq
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at hq'
    rw [hν₀, inner_smul_right]
    have := hq' α hα hr
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    nlinarith
  have hmem : Rr.vector (ν₀ ≫ f) ∈ a := Rr.vector_mem_subtorusSpace f ν₀
  refine ⟨ν₀, ⟨hmem, fun α hα hr => ?_⟩, ?_⟩
  · intro h0
    have := hsign α hα hr
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  · ext α
    simp only [posSet, Finset.mem_filter]
    refine and_congr_right fun hα => ?_
    by_cases hr : restrictedRoot a α = 0
    · rw [inner_eq_zero_of_restrictedRoot_eq_zero hr hmem,
        inner_eq_zero_of_restrictedRoot_eq_zero hr hreg.1]
    · have hs := hsign α hα hr
      constructor
      · intro hpos
        by_contra hneg
        push Not at hneg
        nlinarith
      · intro hpos
        by_contra hneg
        push Not at hneg
        nlinarith

/-- Two chambers adjacent along `v` have a cocharacter in their common wall: its vector is
orthogonal to `v`, and every root whose restriction is not a multiple of `v` has at it the sign
it has on both chambers. -/
theorem exists_wall_cocharacter (f : A ⟶ A₀) {S S' : Finset E}
    (hS : S ∈ parabolics R (Rr.subtorusSpace f)) (hS' : S' ∈ parabolics R (Rr.subtorusSpace f))
    {v : Rr.subtorusSpace f} (hv : IsAdjacentAlong R (Rr.subtorusSpace f) S S' v) :
    ∃ ℓ : cocharacterLattice A, ⟪(v : E), Rr.vector (ℓ ≫ f)⟫ = 0 ∧
      ∀ α ∈ R, (∀ t : ℝ, restrictedRoot (Rr.subtorusSpace f) α ≠ t • v) →
        (α ∈ S → 0 < ⟪α, Rr.vector (ℓ ≫ f)⟫) ∧ (α ∉ S → ⟪α, Rr.vector (ℓ ≫ f)⟫ < 0) := by
  classical
  obtain ⟨ν, hreg, hpos⟩ := Rr.exists_regular_cocharacter f hS
  obtain ⟨ν', hreg', hpos'⟩ := Rr.exists_regular_cocharacter f hS'
  obtain ⟨hv₀, hv₁, hadj⟩ := hv
  obtain ⟨α₀, hα₀S, hα₀⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv₀).1
  obtain ⟨α₁, hα₁S', hα₁⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hv₁).1
  have hα₀S' : α₀ ∈ posSet R (Rr.vector (ν ≫ f)) := by rw [hpos]; exact hα₀S
  have hα₁S'' : α₁ ∈ posSet R (Rr.vector (ν' ≫ f)) := by rw [hpos']; exact hα₁S'
  have hα₀R : α₀ ∈ R := (Finset.mem_filter.1 hα₀S').1
  have hα₀pos : 0 < ⟪α₀, Rr.vector (ν ≫ f)⟫ := (Finset.mem_filter.1 hα₀S').2
  have hα₁pos : 0 < ⟪α₁, Rr.vector (ν' ≫ f)⟫ := (Finset.mem_filter.1 hα₁S'').2
  have hmem : ∀ μ : cocharacterLattice A, Rr.vector (μ ≫ f) ∈ Rr.subtorusSpace f :=
    Rr.vector_mem_subtorusSpace f
  have hvx : ∀ μ : cocharacterLattice A,
      ⟪(v : E), Rr.vector (μ ≫ f)⟫ = ⟪α₀, Rr.vector (μ ≫ f)⟫ := by
    intro μ
    rw [← hα₀, inner_restrictedRoot_of_mem α₀ (hmem μ)]
  have hneg : ⟪α₀, Rr.vector (ν' ≫ f)⟫ < 0 := by
    have e1 := hvx ν'
    have e2 := inner_restrictedRoot_of_mem α₁ (hmem ν')
    rw [hα₁, Submodule.coe_neg, inner_neg_left] at e2
    linarith
  obtain ⟨z, hz⟩ := Rr.exists_int_inner_vector hα₀R (ν ≫ f)
  obtain ⟨z', hz'⟩ := Rr.exists_int_inner_vector hα₀R (ν' ≫ f)
  have hzpos : (0 : ℝ) < z := hz ▸ hα₀pos
  have hz'neg : (z' : ℝ) < 0 := hz' ▸ hneg
  refine ⟨(-z') • ν + z • ν', ?_, fun α hα hnot => ?_⟩
  · rw [hvx, ← Rr.subtorusVectorHom_apply, map_add, map_zsmul, map_zsmul, inner_add_right,
      ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_smul_right,
      Rr.subtorusVectorHom_apply, Rr.subtorusVectorHom_apply, hz, hz']
    push_cast
    ring
  · have hr : restrictedRoot (Rr.subtorusSpace f) α ≠ 0 := by simpa using hnot 0
    have hiff := hadj α hα hnot
    have h1 := hreg.2 α hα hr
    have h2 := hreg'.2 α hα hr
    have hval : ⟪α, Rr.vector (((-z') • ν + z • ν') ≫ f)⟫ =
        (-z' : ℝ) * ⟪α, Rr.vector (ν ≫ f)⟫ + (z : ℝ) * ⟪α, Rr.vector (ν' ≫ f)⟫ := by
      rw [← Rr.subtorusVectorHom_apply, map_add, map_zsmul, map_zsmul, inner_add_right,
        ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right,
        inner_smul_right, Rr.subtorusVectorHom_apply, Rr.subtorusVectorHom_apply]
      push_cast
      ring
    rw [hval]
    have hS_iff : α ∈ S ↔ 0 < ⟪α, Rr.vector (ν ≫ f)⟫ := by
      rw [← hpos]; simp [posSet, hα]
    have hS'_iff : α ∈ S' ↔ 0 < ⟪α, Rr.vector (ν' ≫ f)⟫ := by
      rw [← hpos']; simp [posSet, hα]
    constructor
    · intro hαS
      have p1 := hS_iff.1 hαS
      have p2 := hS'_iff.1 (hiff.1 hαS)
      nlinarith
    · intro hαS
      have p1 : ⟪α, Rr.vector (ν ≫ f)⟫ < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h => hαS (hS_iff.2 h)) h1
      have p2 : ⟪α, Rr.vector (ν' ≫ f)⟫ < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h => hαS (hiff.2 (hS'_iff.2 h))) h2
      nlinarith

end RootRealization

end Langlands.Endoscopy.Weighted

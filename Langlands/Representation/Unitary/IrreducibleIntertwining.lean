import Mathlib.Analysis.InnerProductSpace.Adjoint
import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.Unitary.DiscretePart

/-! # Intertwining isometries between irreducible subrepresentations

For a representation of a group by norm-preserving operators on a complex Hilbert space, two
irreducible subrepresentations that are not orthogonal for some bounded intertwining operator are
unitarily equivalent (`exists_linearIsometryEquiv_of_inner_ne_zero`); the proof uses Schur's lemma
`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`. Consequently, if the group is the
product of two commuting subgroups, any two irreducible subrepresentations of the first factor
that lie in one irreducible subrepresentation of the whole group are unitarily equivalent
(`exists_linearIsometryEquiv_of_le_of_commute`). -/

noncomputable section

set_option autoImplicit false

open scoped ComplexInnerProductSpace

namespace Langlands.Analysis

section Intertwining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The operator `ρ h` of a representation by norm-preserving operators, as a continuous linear
map. -/
def isometricOperator {H : Type*} [Monoid H] (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (h : H) : E →L[ℂ] E :=
  (⟨ρ h, hρ h⟩ : E →ₗᵢ[ℂ] E).toContinuousLinearMap

/-- The operator `isometricOperator ρ hρ h` acts as `ρ h`. -/
theorem isometricOperator_apply {H : Type*} [Monoid H] (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (h : H) (x : E) :
    isometricOperator ρ hρ h x = ρ h x :=
  rfl

variable {H : Type*} [Group H]

/-- For a representation by norm-preserving operators, the adjoint of `ρ h` is `ρ h⁻¹`. -/
theorem inner_map_eq_inner_inv (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (h : H) (x y : E) :
    ⟪ρ h x, y⟫ = ⟪x, ρ h⁻¹ y⟫ :=
  calc ⟪ρ h x, y⟫ = ⟪ρ h x, ρ h (ρ h⁻¹ y)⟫ := by rw [Representation.self_inv_apply]
    _ = ⟪x, ρ h⁻¹ y⟫ := (⟨ρ h, hρ h⟩ : E →ₗᵢ[ℂ] E).inner_map_map x (ρ h⁻¹ y)

/-- Projecting the left argument onto `W` does not change its inner product with a vector of
`W`. -/
theorem inner_starProjection_left_of_mem (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (z : E) {y : E} (hy : y ∈ W) : ⟪W.starProjection z, y⟫ = ⟪z, y⟫ := by
  have h := Submodule.starProjection_inner_eq_zero (K := W) z y hy
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- Projecting the right argument onto `W` does not change its inner product with a vector of
`W`. -/
theorem inner_starProjection_right_of_mem (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (z : E) {x : E} (hx : x ∈ W) : ⟪x, W.starProjection z⟫ = ⟪x, z⟫ := by
  rw [← inner_conj_symm, inner_starProjection_left_of_mem W z hx, inner_conj_symm]

/-- The orthogonal projection onto a subspace invariant under a representation by
norm-preserving operators commutes with the representation. -/
theorem starProjection_map_of_invariant (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (W : Submodule ℂ E) [W.HasOrthogonalProjection]
    (hW : ∀ (h : H), ∀ x ∈ W, ρ h x ∈ W) (h : H) (z : E) :
    W.starProjection (ρ h z) = ρ h (W.starProjection z) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW h _ (W.starProjection_apply_mem z)) fun w hw => ?_
  rw [← map_sub, inner_map_eq_inner_inv ρ hρ h,
    Submodule.starProjection_inner_eq_zero _ _ (hW h⁻¹ w hw)]

/-- The closed subspaces of an irreducible subrepresentation `W`, invariant under the restricted
operators, are `0` and `W`. -/
theorem eq_bot_or_eq_top_of_isIrreducibleSubrepresentation (ρ : Representation ℂ H E)
    {W : Submodule ℂ E} (hW : IsIrreducibleSubrepresentation ρ W) (U : H → W →L[ℂ] W)
    (hU : ∀ (h : H) (x : W), (U h x : E) = ρ h x) (N : Submodule ℂ W)
    (hNc : IsClosed (N : Set W)) (hNi : ∀ (h : H), ∀ x ∈ N, U h x ∈ N) : N = ⊥ ∨ N = ⊤ := by
  have hle : N.map W.subtype ≤ W := Submodule.map_subtype_le W N
  have hc : IsClosed ((N.map W.subtype : Submodule ℂ E) : Set E) := by
    rw [Submodule.map_coe]
    exact hW.1.isClosedEmbedding_subtypeVal.isClosedMap _ hNc
  have hi : ∀ (h : H), ∀ x ∈ N.map W.subtype, ρ h x ∈ N.map W.subtype := by
    rintro h _ ⟨a, ha, rfl⟩
    exact ⟨U h a, hNi h a ha, hU h a⟩
  rcases hW.2.2.2 _ hle hc hi with h0 | hT
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : (x : E) ∈ N.map W.subtype := ⟨x, hx, rfl⟩
    rw [h0, Submodule.mem_bot] at hx'
    exact Subtype.ext hx'
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have hx' : (x : E) ∈ N.map W.subtype := by
      rw [hT]
      exact x.2
    obtain ⟨a, ha, hax⟩ := hx'
    rwa [← Subtype.ext hax]

/-- **Non-orthogonal irreducible subrepresentations are equivalent.** Let `ρ` be a
representation of a group by norm-preserving operators on a Hilbert space, `W₁` and `W₂`
irreducible subrepresentations, and `B`, `B'` bounded operators commuting with `ρ` with
`⟪B x, y⟫ = ⟪x, B' y⟫`. If `⟪B x, y⟫ ≠ 0` for some `x ∈ W₁` and `y ∈ W₂`, then a linear isometric
equivalence from `W₁` onto `W₂` intertwines the actions. -/
theorem exists_linearIsometryEquiv_of_inner_ne_zero [CompleteSpace E]
    (ρ : Representation ℂ H E) (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) {W₁ W₂ : Submodule ℂ E}
    (h₁ : IsIrreducibleSubrepresentation ρ W₁) (h₂ : IsIrreducibleSubrepresentation ρ W₂)
    (B B' : E →L[ℂ] E) (hB : ∀ (h : H) (x : E), B (ρ h x) = ρ h (B x))
    (hB' : ∀ (h : H) (x : E), B' (ρ h x) = ρ h (B' x)) (hBB' : ∀ x y : E, ⟪B x, y⟫ = ⟪x, B' y⟫)
    (hne : ∃ x ∈ W₁, ∃ y ∈ W₂, ⟪B x, y⟫ ≠ 0) :
    ∃ u : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : H) (x y : W₁), (y : E) = ρ g x → (u y : E) = ρ g (u x) := by
  have : CompleteSpace W₁ := h₁.1.completeSpace_coe
  have : CompleteSpace W₂ := h₂.1.completeSpace_coe
  -- the restricted operators
  obtain ⟨U₁, hU₁⟩ : ∃ U : H →* (W₁ →L[ℂ] W₁), ∀ (h : H) (x : W₁), (U h x : E) = ρ h x :=
    ⟨{ toFun := fun h => ((isometricOperator ρ hρ h).comp W₁.subtypeL).codRestrict W₁
          fun x => h₁.2.2.1 h x x.2
       map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (by
          change ρ 1 x = x
          rw [map_one]
          rfl)
       map_mul' := fun a b => ContinuousLinearMap.ext fun x => Subtype.ext (by
          change ρ (a * b) x = ρ a (ρ b x)
          rw [map_mul]
          rfl) }, fun _ _ => rfl⟩
  obtain ⟨U₂, hU₂⟩ : ∃ U : H → W₂ →L[ℂ] W₂, ∀ (h : H) (x : W₂), (U h x : E) = ρ h x :=
    ⟨fun h => ((isometricOperator ρ hρ h).comp W₂.subtypeL).codRestrict W₂
      fun x => h₂.2.2.1 h x x.2, fun _ _ => rfl⟩
  -- the compressions of `B` and `B'`
  obtain ⟨A, hAc⟩ : ∃ A : W₁ →L[ℂ] W₂, ∀ x : W₁, (A x : E) = W₂.starProjection (B x) :=
    ⟨W₂.orthogonalProjectionOnto ∘L B ∘L W₁.subtypeL, fun _ => rfl⟩
  obtain ⟨A', hA'c⟩ : ∃ A : W₂ →L[ℂ] W₁, ∀ x : W₂, (A x : E) = W₁.starProjection (B' x) :=
    ⟨W₁.orthogonalProjectionOnto ∘L B' ∘L W₂.subtypeL, fun _ => rfl⟩
  have hA : ∀ (h : H) (x : W₁), A (U₁ h x) = U₂ h (A x) := by
    intro h x
    apply Subtype.ext
    rw [hAc, hU₁, hB, starProjection_map_of_invariant ρ hρ W₂ h₂.2.2.1, hU₂, hAc]
  have hA' : ∀ (h : H) (x : W₂), A' (U₂ h x) = U₁ h (A' x) := by
    intro h x
    apply Subtype.ext
    rw [hA'c, hU₂, hB', starProjection_map_of_invariant ρ hρ W₁ h₁.2.2.1, hU₁, hA'c]
  have hAA' : ∀ (x : W₁) (y : W₂), ⟪A x, y⟫ = ⟪x, A' y⟫ := by
    intro x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hAc, hA'c,
      inner_starProjection_left_of_mem W₂ _ y.2, hBB', inner_starProjection_right_of_mem W₁ _ x.2]
  -- `A' ∘ A` commutes with the action on `W₁`, hence is a scalar (Schur's lemma)
  have hTcomm : ∀ h : H, Commute (A'.comp A) (U₁ h) := by
    intro h
    show (A'.comp A) * U₁ h = U₁ h * (A'.comp A)
    refine ContinuousLinearMap.ext fun x => ?_
    change A' (A (U₁ h x)) = U₁ h (A' (A x))
    rw [hA, hA']
  have : Nontrivial W₁ := Submodule.nontrivial_iff_ne_bot.mpr h₁.2.1
  obtain ⟨c₀, hc₀⟩ := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute U₁
    (fun h v w => by
      rw [Submodule.coe_inner, Submodule.coe_inner, hU₁, hU₁]
      exact (⟨ρ h, hρ h⟩ : E →ₗᵢ[ℂ] E).inner_map_map v w)
    ⟨inferInstance, eq_bot_or_eq_top_of_isIrreducibleSubrepresentation ρ h₁ U₁ hU₁⟩
    (A'.comp A) hTcomm
  have hTx : ∀ x : W₁, A' (A x) = c₀ • x := fun x =>
    congrArg (fun T : W₁ →L[ℂ] W₁ => T x) hc₀
  have hnorm₀ : ∀ x : W₁, ‖A x‖ ^ 2 = RCLike.re c₀ * ‖x‖ ^ 2 := by
    intro x
    have h1 : ⟪A x, A x⟫ = c₀ * ⟪x, x⟫ := by rw [hAA', hTx, inner_smul_right]
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h1,
      inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, RCLike.re_mul_ofReal,
      RCLike.ofReal_re]
  obtain ⟨c, hnorm⟩ : ∃ c : ℝ, ∀ x : W₁, ‖A x‖ ^ 2 = c * ‖x‖ ^ 2 := ⟨_, hnorm₀⟩
  -- `A` is nonzero, so `c > 0`
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hne
  have hA0 : A ⟨x₀, hx₀⟩ ≠ 0 := by
    intro h0
    have h1 : ⟪A ⟨x₀, hx₀⟩, (⟨y₀, hy₀⟩ : W₂)⟫ = ⟪B x₀, y₀⟫ := by
      rw [Submodule.coe_inner, hAc]
      exact inner_starProjection_left_of_mem W₂ _ hy₀
    rw [h0, inner_zero_left] at h1
    exact hxy h1.symm
  have hcpos : 0 < c := by
    have h4 := hnorm ⟨x₀, hx₀⟩
    have h5 : 0 < ‖A ⟨x₀, hx₀⟩‖ := norm_pos_iff.mpr hA0
    nlinarith [sq_nonneg ‖(⟨x₀, hx₀⟩ : W₁)‖]
  have hsq : ∀ x : W₁, ‖A x‖ = Real.sqrt c * ‖x‖ := by
    intro x
    rw [← Real.sqrt_sq (norm_nonneg (A x)), hnorm x, Real.sqrt_mul hcpos.le,
      Real.sqrt_sq (norm_nonneg x)]
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
  -- the normalized operator is an isometry
  obtain ⟨s, hs⟩ : ∃ s : ℂ, ‖s‖ = (Real.sqrt c)⁻¹ :=
    ⟨((Real.sqrt c)⁻¹ : ℝ), by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c))]⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u : W₁ →ₗᵢ[ℂ] W₂, ∀ x, u x = s • A x :=
    ⟨{ toLinearMap := s • (A : W₁ →ₗ[ℂ] W₂)
       norm_map' := fun x => by
        change ‖s • A x‖ = ‖x‖
        rw [norm_smul, hs, hsq x, ← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul] },
     fun _ => rfl⟩
  have hu₀i : ∀ (h : H) (x : W₁), u₀ (U₁ h x) = U₂ h (u₀ x) := by
    intro h x
    rw [hu₀, hu₀, hA, ContinuousLinearMap.map_smul]
  -- the range of the isometry is a nonzero closed invariant subspace of `W₂`, hence all of `W₂`
  obtain ⟨R, hR⟩ : ∃ R : Submodule ℂ E, R = (LinearMap.range u₀.toLinearMap).map W₂.subtype :=
    ⟨_, rfl⟩
  have hRmem : ∀ z : E, z ∈ R ↔ ∃ x : W₁, ((u₀ x : W₂) : E) = z := by
    intro z
    rw [hR, Submodule.mem_map]
    constructor
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨u₀ x, ⟨x, rfl⟩, rfl⟩
  have hRle : R ≤ W₂ := by
    intro z hz
    obtain ⟨x, rfl⟩ := (hRmem z).mp hz
    exact (u₀ x).2
  have hRc : IsClosed (R : Set E) := by
    have hset : (R : Set E) = Set.range fun x : W₁ => ((u₀ x : W₂) : E) :=
      Set.ext fun z => (hRmem z).trans Set.mem_range.symm
    rw [hset]
    exact (W₂.subtypeₗᵢ.comp u₀).isometry.isClosedEmbedding.isClosed_range
  have hRi : ∀ (h : H), ∀ z ∈ R, ρ h z ∈ R := by
    intro h z hz
    obtain ⟨x, rfl⟩ := (hRmem z).mp hz
    exact (hRmem _).mpr ⟨U₁ h x, by rw [hu₀i, hU₂]⟩
  have hRne : R ≠ ⊥ := by
    intro hbot
    have hmem := (hRmem _).mpr ⟨⟨x₀, hx₀⟩, rfl⟩
    rw [hbot, Submodule.mem_bot, ZeroMemClass.coe_eq_zero] at hmem
    have hn := u₀.norm_map ⟨x₀, hx₀⟩
    rw [hmem, norm_zero] at hn
    apply hA0
    rw [norm_eq_zero.mp hn.symm, map_zero]
  have hRW : R = W₂ := (h₂.2.2.2 R hRle hRc hRi).resolve_left hRne
  have hsurj : Function.Surjective u₀ := by
    intro y
    have hy : (y : E) ∈ R := by
      rw [hRW]
      exact y.2
    obtain ⟨x, hx⟩ := (hRmem _).mp hy
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨LinearIsometryEquiv.ofSurjective u₀ hsurj, fun g x y hy => ?_⟩
  have hy' : y = U₁ g x := Subtype.ext (hy.trans (hU₁ g x).symm)
  rw [LinearIsometryEquiv.coe_ofSurjective, hy', hu₀i, hU₂]

/-- **Irreducible subrepresentations of one factor of a commuting product are equivalent.** Let
`ρ` be a representation of a group `G` by norm-preserving operators on a Hilbert space, `V` an
irreducible subrepresentation of `ρ`, and `ι : H →* G`, `κ : K →* G` homomorphisms with commuting
images such that `G = ι(H) κ(K)`. Then any two irreducible subrepresentations of the restriction of
`ρ` to `H` contained in `V` are equivalent: a linear isometric equivalence between them intertwines
the actions of `H`. -/
theorem exists_linearIsometryEquiv_of_le_of_commute [CompleteSpace E] {G K : Type*} [Group G]
    [Group K]
    (ρ : Representation ℂ G E) (hρ : ∀ (g : G) (x : E), ‖ρ g x‖ = ‖x‖) {V : Submodule ℂ E}
    (hV : IsIrreducibleSubrepresentation ρ V) (ι : H →* G) (κ : K →* G)
    (hcomm : ∀ (h : H) (k : K), ι h * κ k = κ k * ι h)
    (hgen : ∀ g : G, ∃ (h : H) (k : K), g = ι h * κ k)
    {W₁ W₂ : Submodule ℂ E} (hW₁ : W₁ ≤ V) (hW₂ : W₂ ≤ V)
    (h₁ : IsIrreducibleSubrepresentation (ρ.comp ι) W₁)
    (h₂ : IsIrreducibleSubrepresentation (ρ.comp ι) W₂) :
    ∃ u : W₁ ≃ₗᵢ[ℂ] W₂, ∀ (g : H) (x y : W₁),
      (y : E) = ρ.comp ι g x → (u y : E) = ρ.comp ι g (u x) := by
  obtain ⟨y₀, hy₀, hy₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₂.2.1
  have hex : ∃ k : K, ∃ x ∈ W₁, ⟪ρ (κ k) x, y₀⟫ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    set S : Submodule ℂ E := ⨆ k : K, W₁.map (ρ (κ k)) with hS
    have hSV : S ≤ V := iSup_le fun k => by
      rintro _ ⟨x, hx, rfl⟩
      exact hV.2.2.1 (κ k) x (hW₁ hx)
    have hMV : S.topologicalClosure ≤ V := S.topologicalClosure_minimal hSV hV.1
    have hW₁M : W₁ ≤ S.topologicalClosure := fun x hx =>
      S.le_topologicalClosure (Submodule.mem_iSup_of_mem 1 ⟨x, hx, by simp⟩)
    have hMne : S.topologicalClosure ≠ ⊥ := fun h0 =>
      h₁.2.1 (le_bot_iff.mp (hW₁M.trans h0.le))
    have hMi : ∀ (g : G), ∀ x ∈ S.topologicalClosure, ρ g x ∈ S.topologicalClosure := by
      intro g
      obtain ⟨h, k, rfl⟩ := hgen g
      have hS' : S ≤ S.topologicalClosure.comap
          (isometricOperator ρ hρ (ι h * κ k) : E →ₗ[ℂ] E) :=
        iSup_le fun k' => by
          rintro _ ⟨x, hx, rfl⟩
          have hg : ι h * κ k * κ k' = κ (k * k') * ι h := by
            rw [mul_assoc, ← map_mul κ, hcomm]
          have heq : ρ (ι h * κ k) (ρ (κ k') x) = ρ (κ (k * k')) (ρ (ι h) x) := by
            change (ρ (ι h * κ k) * ρ (κ k')) x = (ρ (κ (k * k')) * ρ (ι h)) x
            rw [← map_mul, ← map_mul, hg]
          change ρ (ι h * κ k) (ρ (κ k') x) ∈ S.topologicalClosure
          rw [heq]
          exact S.le_topologicalClosure
            (Submodule.mem_iSup_of_mem (k * k') (Submodule.mem_map_of_mem (h₁.2.2.1 h x hx)))
      have hcl : IsClosed
          ((S.topologicalClosure.comap (isometricOperator ρ hρ (ι h * κ k) : E →ₗ[ℂ] E) :
            Submodule ℂ E) : Set E) :=
        S.isClosed_topologicalClosure.preimage (isometricOperator ρ hρ (ι h * κ k)).continuous
      intro x hx
      exact S.topologicalClosure_minimal hS' hcl hx
    have hMV' : S.topologicalClosure = V :=
      (hV.2.2.2 _ hMV S.isClosed_topologicalClosure hMi).resolve_left hMne
    have hMo : S.topologicalClosure ≤ (ℂ ∙ y₀)ᗮ := by
      refine S.topologicalClosure_minimal (iSup_le fun k => ?_) (Submodule.isClosed_orthogonal _)
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hcon k x hx)
    have hy₀o : y₀ ∈ (ℂ ∙ y₀)ᗮ := hMo (hMV' ▸ hW₂ hy₀)
    exact hy₀0 (inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy₀o))
  obtain ⟨k, x₀, hx₀, hne⟩ := hex
  refine exists_linearIsometryEquiv_of_inner_ne_zero (ρ.comp ι) (fun h x => hρ (ι h) x) h₁ h₂
    (isometricOperator ρ hρ (κ k)) (isometricOperator ρ hρ (κ k⁻¹)) (fun h x => ?_)
    (fun h x => ?_) (fun x y => ?_) ⟨x₀, hx₀, y₀, hy₀, hne⟩
  · change (ρ (κ k) * ρ (ι h)) x = (ρ (ι h) * ρ (κ k)) x
    rw [← map_mul, ← map_mul, hcomm]
  · change (ρ (κ k⁻¹) * ρ (ι h)) x = (ρ (ι h) * ρ (κ k⁻¹)) x
    rw [← map_mul, ← map_mul, hcomm]
  · change ⟪ρ (κ k) x, y⟫ = ⟪x, ρ (κ k⁻¹) y⟫
    rw [map_inv]
    exact inner_map_eq_inner_inv ρ hρ (κ k) x y

end Intertwining

end Langlands.Analysis

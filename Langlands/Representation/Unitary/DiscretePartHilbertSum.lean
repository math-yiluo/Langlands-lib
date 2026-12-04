import Langlands.Representation.Unitary.DiscretePartCriteria
import Langlands.TraceFormula.UnitarySchurHilbertSumProof

/-! # The discrete part of a unitary representation is a Hilbert sum of irreducibles

For a norm-preserving representation `ρ` of a group on a complex Hilbert space:

* `exists_irreducible_le_of_starProjection_ne_zero`: if the orthogonal projection onto a closed
  invariant subspace `Q` does not vanish on an irreducible subrepresentation `V`, then `Q`
  contains an irreducible subrepresentation (a rescaling of the projection restricted to `V`
  is an isometric intertwiner, by Schur's lemma);
* `exists_irreducible_le_of_le_discretePart`: every nonzero closed invariant subspace of the
  discrete part contains an irreducible subrepresentation;
* `exists_orthogonal_irreducible_family`: the discrete part is the closure of the sum of a
  pairwise orthogonal family of irreducible subrepresentations (Zorn's lemma).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open ContinuousLinearMap (adjoint)

universe uH uE

variable {H : Type uH} [Group H] {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The bounded operators of a norm-preserving representation. -/
def boundedAction (ρ : Representation ℂ H E) (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) :
    H →* (E →L[ℂ] E) where
  toFun h := (ρ h).mkContinuous 1 (fun x => by simp [hρ])
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    simp [map_mul]

@[simp]
theorem boundedAction_apply (ρ : Representation ℂ H E) (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖)
    (h : H) (x : E) : boundedAction ρ hρ h x = ρ h x := by
  simp [boundedAction]

/-- The closure of the sum of a family of invariant subspaces is invariant. -/
theorem topologicalClosure_sSup_invariant (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (A : Set (Submodule ℂ E))
    (hA : ∀ V ∈ A, ∀ (h : H), ∀ x ∈ V, ρ h x ∈ V) :
    ∀ (h : H), ∀ x ∈ (sSup A).topologicalClosure, ρ h x ∈ (sSup A).topologicalClosure := by
  intro h
  let S : Submodule ℂ E := sSup A
  have hS : ∀ x ∈ S, ρ h x ∈ S := by
    intro x hx
    have hx' : x ∈ ⨆ V : A, V.1 := by rwa [← sSup_eq_iSup']
    refine Submodule.iSup_induction (fun V : A => V.1)
      (motive := fun y => ρ h y ∈ S) hx' ?_ ?_ ?_
    · intro V y hy
      exact (le_sSup (s := A) V.2) (hA V.1 V.2 h y hy)
    · simp
    · intro y z hy hz
      simpa using S.add_mem hy hz
  have hcont : Continuous (boundedAction ρ hρ h) := (boundedAction ρ hρ h).continuous
  intro x hx
  have hmaps : Set.MapsTo (boundedAction ρ hρ h) (S : Set E) (S : Set E) := fun y hy => by
    simpa using hS y hy
  have hx' : x ∈ closure (S : Set E) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have := hmaps.closure hcont hx'
  change ρ h x ∈ (S.topologicalClosure : Set E)
  rw [Submodule.topologicalClosure_coe]
  simpa using this

/-- The discrete part is invariant. -/
theorem discretePart_invariant (ρ : Representation ℂ H E) (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) :
    ∀ (h : H), ∀ x ∈ discretePart ρ, ρ h x ∈ discretePart ρ :=
  topologicalClosure_sSup_invariant ρ hρ _ fun _ hV => hV.2.2.1

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The orthogonal projection onto a closed invariant subspace commutes with the action. -/
theorem starProjection_map_comm (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) {Q : Submodule ℂ E} [Q.HasOrthogonalProjection]
    (hQi : ∀ (h : H), ∀ x ∈ Q, ρ h x ∈ Q) (h : H) (x : E) :
    Q.starProjection (ρ h x) = ρ h (Q.starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (hQi h _ (Q.starProjection_apply_mem x))
  rw [← map_sub]
  exact orthogonal_invariant hρ hQi h _ (Q.sub_starProjection_mem_orthogonal x)

/-- If the orthogonal projection onto a closed invariant subspace `Q` does not vanish on an
irreducible subrepresentation `V`, then `Q` contains an irreducible subrepresentation: the image
of `V`, by Schur's lemma applied to `T* T` for the projection `T` restricted to `V`. -/
theorem exists_irreducible_le_of_starProjection_ne_zero (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) {V Q : Submodule ℂ E}
    (hV : IsIrreducibleSubrepresentation ρ V) (hQc : IsClosed (Q : Set E))
    (hQi : ∀ (h : H), ∀ x ∈ Q, ρ h x ∈ Q) {x : E} (hxV : x ∈ V)
    (hxQ : (haveI : CompleteSpace Q := hQc.completeSpace_coe; Q.starProjection x) ≠ 0) :
    ∃ W : Submodule ℂ E, IsIrreducibleSubrepresentation ρ W ∧ W ≤ Q := by
  have : CompleteSpace Q := hQc.completeSpace_coe
  have : CompleteSpace V := hV.1.completeSpace_coe
  let π := boundedAction ρ hρ
  have hVi : ∀ a, ∀ y ∈ V, π a y ∈ V := fun a y hy => by simpa [π] using hV.2.2.1 a y hy
  let πV := Langlands.TraceFormula.IsotypicTrace.restrictAction π V hVi
  -- the projection restricted to `V`
  let T : V →L[ℂ] E := Q.starProjection ∘L V.subtypeL
  have hT : ∀ a (v : V), T (πV a v) = ρ a (T v) := by
    intro a v
    simp only [T, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, πV,
      Langlands.TraceFormula.IsotypicTrace.restrictAction_apply, π, boundedAction_apply]
    exact starProjection_map_comm ρ hρ hQi a v
  have hinner : ∀ a (y z : E), inner ℂ (ρ a y) (ρ a z) = inner ℂ y z :=
    fun a y z => inner_map_map_of_norm hρ a y z
  -- `T* T` commutes with the action on `V`
  let B : V →L[ℂ] V := adjoint T ∘L T
  have hBinner : ∀ v w : V, inner ℂ (B v) w = inner ℂ (T v) (T w) := by
    intro v w
    simp only [B, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hB : ∀ a, Commute B (πV a) := by
    intro a
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
    change inner ℂ (B (πV a v)) w = inner ℂ (πV a (B v)) w
    have hw : w = πV a (πV a⁻¹ w) := by
      have h1 : πV a * πV a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact (congrArg (fun f : V →L[ℂ] V => f w) h1).symm
    rw [hBinner, hT]
    conv_rhs => rw [hw]
    rw [Langlands.TraceFormula.IsotypicTrace.restrictAction_inner π V hVi
      (fun a y z => by simpa [π] using hinner a y z), hBinner]
    conv_lhs => rw [hw, hT]
    rw [hinner]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, B = c • ContinuousLinearMap.id ℂ V := by
    have hnt : Nontrivial V := ⟨⟨⟨x, hxV⟩, 0, fun h => hxQ (by
      have : x = 0 := congrArg Subtype.val h
      simp [this])⟩⟩
    exact Langlands.Archimedean.exists_eq_scalar_of_unitary_commute πV
      (Langlands.TraceFormula.IsotypicTrace.restrictAction_inner π V hVi
        (fun a y z => by simpa [π] using hinner a y z))
      ⟨hnt, Langlands.TraceFormula.IsotypicTrace.restrictAction_irreducible π V hVi
        (fun W hWV hWc hWi => hV.2.2.2 W hWV hWc (fun a y hy => by simpa [π] using hWi a y hy))⟩
      B hB
  -- `T` is a multiple of an isometry
  set v₀ : V := ⟨x, hxV⟩ with hv₀
  have hTv₀ : T v₀ ≠ 0 := hxQ
  have hv₀ne : v₀ ≠ 0 := fun h => hTv₀ (by rw [h, map_zero])
  have hnorm : ∀ v : V, ((‖T v‖ : ℝ) : ℂ) ^ 2 = (starRingEnd ℂ) c * ((‖v‖ : ℝ) : ℂ) ^ 2 := by
    intro v
    have h1 := hBinner v v
    rw [hc] at h1
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left]
      at h1
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact h1.symm
  have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.2 hv₀ne
  set r : ℝ := ‖T v₀‖ / ‖v₀‖ with hr
  have hrpos : 0 < r := div_pos (norm_pos_iff.2 hTv₀) hv₀pos
  have hcr : (starRingEnd ℂ) c = ((r ^ 2 : ℝ) : ℂ) := by
    have h0 := hnorm v₀
    have hv₀c : ((‖v₀‖ : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hv₀pos.ne')
    rw [hr, div_pow]
    push_cast
    rw [eq_div_iff hv₀c]
    exact h0.symm
  have hTnorm : ∀ v : V, ‖T v‖ = r * ‖v‖ := by
    intro v
    have h1 := hnorm v
    rw [hcr] at h1
    have h2 : ‖T v‖ ^ 2 = (r * ‖v‖) ^ 2 := by
      have : (((‖T v‖ ^ 2 : ℝ)) : ℂ) = (((r * ‖v‖) ^ 2 : ℝ) : ℂ) := by
        have h1' := h1
        push_cast at h1'
        push_cast
        rw [h1']
        ring
      exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hrpos.le (norm_nonneg _))
      two_ne_zero).1 h2
  -- the image of `V`
  let W : Submodule ℂ E := LinearMap.range (T : V →ₗ[ℂ] E)
  have hWset : (W : Set E) = Set.range T := by
    ext y
    simp [W, LinearMap.mem_range]
  have hWclosed : IsClosed (W : Set E) := by
    rw [hWset]
    refine (ContinuousLinearMap.antilipschitz_of_bound T (K := Real.toNNReal r⁻¹)
      fun v => ?_).isClosed_range T.uniformContinuous
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hrpos.le), hTnorm v, ← mul_assoc,
      inv_mul_cancel₀ hrpos.ne', one_mul]
  have hWQ : W ≤ Q := by
    rintro _ ⟨v, rfl⟩
    exact Q.starProjection_apply_mem _
  have hWinv : ∀ (a : H), ∀ y ∈ W, ρ a y ∈ W := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨πV a v, hT a v⟩
  refine ⟨W, ⟨hWclosed, ?_, hWinv, ?_⟩, hWQ⟩
  · intro hW
    apply hTv₀
    have : T v₀ ∈ W := ⟨v₀, rfl⟩
    rw [hW] at this
    exact (Submodule.mem_bot ℂ).1 this
  · intro W' hW'W hW'c hW'i
    let V' : Submodule ℂ E := (W'.comap (T : V →ₗ[ℂ] E)).map V.subtype
    have hV'V : V' ≤ V := Submodule.map_subtype_le _ _
    have hV'c : IsClosed (V' : Set E) := by
      have h1 : IsClosed ((T : V → E) ⁻¹' (W' : Set E)) := hW'c.preimage T.continuous
      have h2 := hV.1.isClosedEmbedding_subtypeVal.isClosedMap _ h1
      have h3 : (V' : Set E) = Subtype.val '' ((T : V → E) ⁻¹' (W' : Set E)) := by
        ext y
        simp [V']
      rw [h3]
      convert h2 using 2
    have hV'i : ∀ (a : H), ∀ y ∈ V', ρ a y ∈ V' := by
      rintro a _ ⟨v, hv, rfl⟩
      refine ⟨πV a v, ?_, ?_⟩
      · change T (πV a v) ∈ W'
        rw [hT]
        exact hW'i a _ hv
      · simp [πV, π]
    rcases hV.2.2.2 V' hV'V hV'c hV'i with h | h
    · left
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨v, rfl⟩ := hW'W hy
      have hv : (v : E) ∈ V' := ⟨v, hy, rfl⟩
      rw [h] at hv
      have : v = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 hv)
      simp [this]
    · right
      refine le_antisymm hW'W ?_
      rintro _ ⟨v, rfl⟩
      have hv : (v : E) ∈ V' := by rw [h]; exact v.2
      obtain ⟨v', hv', hvv'⟩ := hv
      have : v' = v := Subtype.ext hvv'
      rw [← this]
      exact hv'


/-- Every nonzero closed invariant subspace of the discrete part contains an irreducible
subrepresentation. -/
theorem exists_irreducible_le_of_le_discretePart (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) {Q : Submodule ℂ E}
    (hQc : IsClosed (Q : Set E)) (hQi : ∀ (h : H), ∀ x ∈ Q, ρ h x ∈ Q) (hQ0 : Q ≠ ⊥)
    (hQd : Q ≤ discretePart ρ) :
    ∃ W : Submodule ℂ E, IsIrreducibleSubrepresentation ρ W ∧ W ≤ Q := by
  have : CompleteSpace Q := hQc.completeSpace_coe
  by_contra hne
  push Not at hne
  have hVQ : ∀ V : Submodule ℂ E, IsIrreducibleSubrepresentation ρ V → V ≤ Qᗮ := by
    intro V hV y hy
    by_contra hy'
    have hPy : Q.starProjection y ≠ 0 := by
      intro h0
      apply hy'
      have h1 := Q.sub_starProjection_mem_orthogonal y
      simpa [h0] using h1
    obtain ⟨W, hW, hWQ⟩ :=
      exists_irreducible_le_of_starProjection_ne_zero ρ hρ hV hQc hQi hy hPy
    exact hne W hW hWQ
  have hd : discretePart ρ ≤ Qᗮ :=
    Submodule.topologicalClosure_minimal _ (sSup_le fun V hV => hVQ V hV)
      (Submodule.isClosed_orthogonal Q)
  apply hQ0
  rw [eq_bot_iff]
  intro y hy
  have h1 := (Submodule.mem_orthogonal _ _).1 (hd (hQd hy)) y hy
  rw [inner_self_eq_zero] at h1
  simp [h1]

/-- Every pairwise orthogonal set `A₀` of irreducible subrepresentations of a norm-preserving
representation extends to a pairwise orthogonal set of irreducible subrepresentations whose sum
is dense in the discrete part. -/
theorem exists_orthogonal_irreducible_family_superset (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) (A₀ : Set (Submodule ℂ E))
    (hA₀ : ∀ P ∈ A₀, IsIrreducibleSubrepresentation ρ P)
    (hA₀o : A₀.Pairwise (fun P P' => P ⟂ P')) :
    ∃ A : Set (Submodule ℂ E), A₀ ⊆ A ∧ (∀ P ∈ A, IsIrreducibleSubrepresentation ρ P) ∧
      A.Pairwise (fun P P' => P ⟂ P') ∧ (sSup A).topologicalClosure = discretePart ρ := by
  let S : Set (Set (Submodule ℂ E)) :=
    {A | (∀ P ∈ A, IsIrreducibleSubrepresentation ρ P) ∧ A.Pairwise (fun P P' => P ⟂ P')}
  obtain ⟨A, hA₀A, hA⟩ := zorn_subset_nonempty S (fun c hcS hc _ => by
    refine ⟨⋃₀ c, ⟨fun P hP => ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs, hPs⟩ := hP
      exact (hcS hs).1 P hPs
    · intro P hP P' hP' hne
      obtain ⟨s, hs, hPs⟩ := hP
      obtain ⟨s', hs', hPs'⟩ := hP'
      rcases hc.total hs hs' with h | h
      · exact (hcS hs').2 (h hPs) hPs' hne
      · exact (hcS hs).2 hPs (h hPs') hne) A₀ ⟨hA₀, hA₀o⟩
  refine ⟨A, hA₀A, hA.prop.1, hA.prop.2, ?_⟩
  set K : Submodule ℂ E := (sSup A).topologicalClosure with hKdef
  have hKd : K ≤ discretePart ρ :=
    Submodule.topologicalClosure_mono (sSup_le fun P hP => le_sSup (hA.prop.1 P hP))
  have hKc : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K := hKc.completeSpace_coe
  have hKi : ∀ (h : H), ∀ x ∈ K, ρ h x ∈ K :=
    topologicalClosure_sSup_invariant ρ hρ A fun P hP => (hA.prop.1 P hP).2.2.1
  by_contra hKne
  let Q : Submodule ℂ E := Kᗮ ⊓ discretePart ρ
  have hQc : IsClosed (Q : Set E) :=
    (Submodule.isClosed_orthogonal K).inter (Submodule.isClosed_topologicalClosure _)
  have hQi : ∀ (h : H), ∀ x ∈ Q, ρ h x ∈ Q := fun h x hx =>
    ⟨orthogonal_invariant hρ hKi h x hx.1, discretePart_invariant ρ hρ h x hx.2⟩
  have hQ0 : Q ≠ ⊥ := by
    intro hQ
    apply hKne
    refine le_antisymm hKd fun y hy => ?_
    have h1 : y - K.starProjection y ∈ Q :=
      ⟨K.sub_starProjection_mem_orthogonal y,
        (discretePart ρ).sub_mem hy (hKd (K.starProjection_apply_mem y))⟩
    rw [hQ, Submodule.mem_bot, sub_eq_zero] at h1
    rw [h1]
    exact K.starProjection_apply_mem y
  obtain ⟨W, hW, hWQ⟩ :=
    exists_irreducible_le_of_le_discretePart ρ hρ hQc hQi hQ0 inf_le_right
  have hWK : W ≤ Kᗮ := hWQ.trans inf_le_left
  have hPK : ∀ P ∈ A, P ≤ K := fun P hP =>
    (le_sSup hP).trans (Submodule.le_topologicalClosure _)
  have hWA : W ∉ A := by
    intro hWA
    apply hW.2.1
    rw [eq_bot_iff]
    intro y hy
    have h1 := (Submodule.mem_orthogonal _ _).1 (hWK hy) y (hPK W hWA hy)
    rw [inner_self_eq_zero] at h1
    simp [h1]
  have hins : insert W A ∈ S := by
    refine ⟨fun P hP => ?_, ?_⟩
    · rcases hP with rfl | hP
      · exact hW
      · exact hA.prop.1 P hP
    · refine Set.pairwise_insert.2 ⟨hA.prop.2, ?_⟩
      intro P hP _
      have h1 : W ⟂ P := Submodule.isOrtho_iff_le.2 (hWK.trans (Submodule.orthogonal_le (hPK P hP)))
      exact ⟨h1, h1.symm⟩
  exact hWA (hA.2 hins (Set.subset_insert W A) (Set.mem_insert W A))

/-- The discrete part of a norm-preserving representation is the closure of the sum of a
pairwise orthogonal family of irreducible subrepresentations. -/
theorem exists_orthogonal_irreducible_family (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) :
    ∃ A : Set (Submodule ℂ E), (∀ P ∈ A, IsIrreducibleSubrepresentation ρ P) ∧
      A.Pairwise (fun P P' => P ⟂ P') ∧ (sSup A).topologicalClosure = discretePart ρ := by
  obtain ⟨A, -, hA⟩ := exists_orthogonal_irreducible_family_superset ρ hρ ∅
    (fun P hP => absurd hP (Set.notMem_empty P)) (Set.pairwise_empty _)
  exact ⟨A, hA⟩

/-- An irreducible subrepresentation of a norm-preserving representation belongs to a pairwise
orthogonal family of irreducible subrepresentations whose sum is dense in the discrete part. -/
theorem exists_orthogonal_irreducible_family_mem (ρ : Representation ℂ H E)
    (hρ : ∀ (h : H) (x : E), ‖ρ h x‖ = ‖x‖) {V : Submodule ℂ E}
    (hV : IsIrreducibleSubrepresentation ρ V) :
    ∃ A : Set (Submodule ℂ E), V ∈ A ∧ (∀ P ∈ A, IsIrreducibleSubrepresentation ρ P) ∧
      A.Pairwise (fun P P' => P ⟂ P') ∧ (sSup A).topologicalClosure = discretePart ρ := by
  obtain ⟨A, hVA, hA⟩ := exists_orthogonal_irreducible_family_superset ρ hρ {V}
    (fun P hP => (Set.mem_singleton_iff.1 hP) ▸ hV) (Set.pairwise_singleton V _)
  exact ⟨A, hVA (Set.mem_singleton V), hA⟩

end Langlands.Analysis

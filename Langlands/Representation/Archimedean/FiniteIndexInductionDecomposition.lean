import Langlands.Representation.Archimedean.FiniteIndexInductionConstituent

/-! # Finite orthogonal decomposition of Hilbert induction -/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A finite collection of pairwise orthogonal, closed irreducible invariant
subspaces whose supremum is `M`. -/
def IsFiniteOrthogonalIrreducibleDecomposition (π : G →* (E →L[ℂ] E))
    (s : Finset (Submodule ℂ E)) (M : Submodule ℂ E) : Prop :=
  (∀ U ∈ s, IsClosed (U : Set E) ∧
    ∃ hU : ∀ (g : G) (x : U), π g x ∈ U,
      IsTopologicallyIrreducible (invariantSubmoduleRepresentation π U hU)) ∧
  (s : Set (Submodule ℂ E)).Pairwise (fun U V => U ⟂ V) ∧ s.sup id = M

variable [CompleteSpace E]

/-- The ascending chain condition on closed invariant subspaces gives a finite
orthogonal decomposition of each closed invariant subspace of a unitary action. -/
theorem exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono
    (π : G →* (E →L[ℂ] E)) (hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hAscending : ∀ W : ℕ → Submodule ℂ E,
      (∀ n, IsClosed (W n : Set E)) → (∀ n g x, x ∈ W n → π g x ∈ W n) → ¬ StrictMono W)
    (M : Submodule ℂ E) (hMclosed : IsClosed (M : Set E))
    (hMstable : ∀ g x, x ∈ M → π g x ∈ M) :
    ∃ s, IsFiniteOrthogonalIrreducibleDecomposition π s M := by
  classical
  let Stable (U : Submodule ℂ E) := ∀ g x, x ∈ U → π g x ∈ U
  let C := {U : Submodule ℂ E // IsClosed (U : Set E) ∧ Stable U}
  have hOrthogonal (U : C) : Stable U.valᗮ := by
    intro g x hx
    let : CompleteSpace U.val := U.property.1.completeSpace_coe
    have hproj := (U.val.starProjection_apply_eq_zero_iff).mpr hx
    apply (U.val.starProjection_apply_eq_zero_iff).mp
    rw [starProjection_commutes_of_invariant π U.val U.property.1 U.property.2 hunit,
      hproj, map_zero]
  have hwf : WellFounded (fun U V : C => U.val < V.val) := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    refine ⟨fun ⟨V, hV⟩ => ?_⟩
    let W (n : ℕ) := (V n).valᗮ
    apply hAscending W (fun n => (V n).val.isClosed_orthogonal) (fun n => hOrthogonal (V n))
    refine strictMono_nat_of_lt_succ fun n => ?_
    refine lt_of_le_of_ne (Submodule.orthogonal_le (hV n).le) fun he => (hV n).ne ?_
    have hback (j : ℕ) : (W j)ᗮ = (V j).val := by
      rw [show (W j)ᗮ = (V j).valᗮᗮ from rfl, Submodule.orthogonal_orthogonal_eq_closure,
        (V j).property.1.submodule_topologicalClosure_eq]
    rw [← hback (n + 1), ← hback n, he]
  suffices h : ∀ U : C, ∃ s, IsFiniteOrthogonalIrreducibleDecomposition π s U.val from
    h ⟨M, hMclosed, hMstable⟩
  intro U
  refine hwf.induction (C := fun U => ∃ s, IsFiniteOrthogonalIrreducibleDecomposition π s U.val)
    U fun U ih => ?_
  by_cases hUzero : U.val = ⊥
  · exact ⟨∅, by simp [IsFiniteOrthogonalIrreducibleDecomposition, hUzero]⟩
  by_cases hProper : ∃ V : C, V.val < U.val ∧ V.val ≠ ⊥
  · obtain ⟨V, hVlt, hVne⟩ := hProper
    let W : C := ⟨V.valᗮ ⊓ U.val, V.val.isClosed_orthogonal.inter U.property.1,
      fun g x hx => ⟨hOrthogonal V g x hx.1, U.property.2 g x hx.2⟩⟩
    have hWle : W.val ≤ U.val := inf_le_right
    have hWV : W.val ≤ V.valᗮ := inf_le_left
    have hWlt : W.val < U.val := by
      refine lt_of_le_of_ne hWle fun hEq => hVne ?_
      have hle : V.val ≤ V.val ⊓ V.valᗮ := le_inf le_rfl (hVlt.le.trans (hEq ▸ hWV))
      rwa [Submodule.inf_orthogonal_eq_bot, le_bot_iff] at hle
    obtain ⟨s, hs, hsOrthogonal, hsSup⟩ := ih V hVlt
    obtain ⟨t, ht, htOrthogonal, htSup⟩ := ih W hWlt
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · intro B hB
      exact (Finset.mem_union.mp hB).elim (hs B) (ht B)
    · rw [Finset.coe_union, Set.pairwise_union]
      refine ⟨hsOrthogonal, htOrthogonal, fun B hB D hD _ => ?_⟩
      have hBV : B ≤ V.val := hsSup ▸ Finset.le_sup (f := id) hB
      have hDW : D ≤ W.val := htSup ▸ Finset.le_sup (f := id) hD
      have hDB : D ⟂ B := (hDW.trans hWV).trans (Submodule.orthogonal_le hBV)
      exact ⟨hDB.symm, hDB⟩
    · let : CompleteSpace V.val := V.property.1.completeSpace_coe
      rw [Finset.sup_union, hsSup, htSup]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hVlt.le
  · let hU (g : G) (x : U.val) : π g x ∈ U.val := U.property.2 g x x.property
    have hIrr : IsTopologicallyIrreducible (invariantSubmoduleRepresentation π U.val hU) := by
      refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hUzero, fun N hN hNstable => ?_⟩
      let V := N.map U.val.subtype
      have hVle : V ≤ U.val := Submodule.map_subtype_le _ _
      have hVclosed : IsClosed (V : Set E) :=
        U.property.1.isClosedEmbedding_subtypeVal.isClosedMap _ hN
      have hVstable : Stable V := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, hNstable g x hx, rfl⟩
      have hinj := Submodule.map_injective_of_injective U.val.injective_subtype
      by_cases hVeq : V = U.val
      · exact Or.inr (hinj (by simpa only [Submodule.map_top, Submodule.range_subtype] using hVeq))
      · have hVzero : V = ⊥ := by
          by_contra hVne
          exact hProper ⟨⟨V, hVclosed, hVstable⟩, lt_of_le_of_ne hVle hVeq, hVne⟩
        exact Or.inl (hinj (by simpa only [Submodule.map_bot] using hVzero))
    refine ⟨{U.val}, ?_, by simp, by simp⟩
    intro V hV
    rw [Finset.mem_singleton.mp hV]
    exact ⟨U.property.1, hU, hIrr⟩

/-- The Hilbert induction of an irreducible unitary action from a normal
subgroup of finite index is a finite orthogonal sum of irreducibles. -/
theorem exists_finiteOrthogonalIrreducibleDecomposition_finiteIndexInducedAction
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π) :
    ∃ s, IsFiniteOrthogonalIrreducibleDecomposition (finiteIndexInducedAction H π) s ⊤ :=
  exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono (finiteIndexInducedAction H π)
    (inner_finiteIndexInducedAction H π hunit) (not_strictMono_finiteIndexInducedAction H π hunit hirr)
    ⊤ isClosed_univ (fun _ _ _ => Submodule.mem_top)

/-- On the inducing subgroup, every closed invariant subspace of the induced
representation is a finite orthogonal sum of irreducibles. -/
theorem exists_finiteOrthogonalIrreducibleDecomposition_restrict_finiteIndexInducedAction
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (M : Submodule ℂ (PiLp 2 (fun _ : G ⧸ H => E)))
    (hM : IsClosed (M : Set (PiLp 2 (fun _ : G ⧸ H => E))))
    (hStable : ∀ (h : H) x, x ∈ M → finiteIndexInducedAction H π (h : G) x ∈ M) :
    ∃ s, IsFiniteOrthogonalIrreducibleDecomposition
      ((finiteIndexInducedAction H π).comp H.subtype) s M :=
  exists_finiteOrthogonalIrreducibleDecomposition_of_no_strictMono
    ((finiteIndexInducedAction H π).comp H.subtype)
    (fun h => inner_finiteIndexInducedAction H π hunit (h : G))
    (not_strictMono_restrict_finiteIndexInducedAction H π hunit hirr) M hM hStable

/-- A nonzero bounded intertwiner of irreducible unitary actions gives an
intertwining linear isometric equivalence. -/
theorem exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : G →* (E →L[ℂ] E)) (ρ : G →* (F →L[ℂ] F))
    (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hρ : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hπirr : IsTopologicallyIrreducible π) (hρirr : IsTopologicallyIrreducible ρ)
    (T : boundedIntertwiners π ρ) (hT : T.val ≠ 0) :
    ∃ e : E ≃ₗᵢ[ℂ] F, ∀ g x, e (π g x) = ρ g (e x) := by
  have hscalar (B : boundedIntertwiners π π) :
      ∃ c : ℂ, B.val = c • ContinuousLinearMap.id ℂ E :=
    exists_eq_scalar_of_unitary_commute π hπ hπirr B.val
      (fun g => ContinuousLinearMap.ext fun x => B.property g x)
  have hnorm (x : E) : ‖T.val x‖ = ‖T.val‖ * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    let u : E := ((‖x‖ : ℂ)⁻¹) • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    have he := (boundedIntertwinerEvaluationIsometry π ρ hπ hρ hscalar u hu).norm_map T
    change ‖T.val u‖ = ‖T.val‖ at he
    dsimp only [u] at he
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, ← div_eq_inv_mul] at he
    exact (div_eq_iff (norm_ne_zero_iff.mpr hx)).mp he
  let c : ℂ := (‖T.val‖ : ℂ)⁻¹
  let L : E →ₗᵢ[ℂ] F :=
    { toLinearMap := c • T.val.toLinearMap
      norm_map' := fun x => by
        change ‖c • T.val x‖ = ‖x‖
        rw [norm_smul, hnorm, show ‖c‖ = ‖T.val‖⁻¹ by
          rw [norm_inv, Complex.norm_real, norm_norm], ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hT), one_mul] }
  have hL (g : G) (x : E) : L (π g x) = ρ g (L x) := by
    change c • T.val (π g x) = ρ g (c • T.val x)
    rw [T.property, map_smul]
  let U := LinearMap.range L.toLinearMap
  have hUclosed : IsClosed (U : Set F) := L.isometry.isClosedEmbedding.isClosed_range
  have hStable (g : G) (y : F) (hy : y ∈ U) : ρ g y ∈ U := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨π g x, hL g x⟩
  have hUne : U ≠ ⊥ := by
    let : Nontrivial E := hπirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hm : L x ∈ U := ⟨x, rfl⟩
    intro hbot
    rw [hbot, Submodule.mem_bot] at hm
    exact hx (L.injective (hm.trans L.map_zero.symm))
  have hTop := (hρirr.2 U hUclosed hStable).resolve_left hUne
  have hSurj : Function.Surjective L := LinearMap.range_eq_top.mp hTop
  exact ⟨LinearIsometryEquiv.ofSurjective L hSurj, hL⟩

/-- An irreducible constituent on the inducing subgroup is unitarily equivalent
to a conjugate of the original action, by a nonzero coordinate projection. -/
theorem exists_linearIsometryEquiv_of_irreducible_restrict_finiteIndexInducedAction
    (H : Subgroup G) [H.Normal] [Fintype (G ⧸ H)] (π : H →* (E →L[ℂ] E))
    (hunit : ∀ (h : H) (x y : E), ⟪π h x, π h y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hirr : IsTopologicallyIrreducible π)
    (M : Submodule ℂ (PiLp 2 (fun _ : G ⧸ H => E))) [CompleteSpace M]
    (hM : ∀ (h : H) (x : M), finiteIndexInducedAction H π (h : G) x ∈ M)
    (hMirr : IsTopologicallyIrreducible
      (invariantSubmoduleRepresentation ((finiteIndexInducedAction H π).comp H.subtype) M hM)) :
    ∃ (q : G ⧸ H) (e : M ≃ₗᵢ[ℂ] E),
      ∀ (h : H) (x : M), e ⟨finiteIndexInducedAction H π (h : G) x, hM h x⟩ =
        π (MulAut.conjNormal q.out h) (e x) := by
  let ρ := invariantSubmoduleRepresentation ((finiteIndexInducedAction H π).comp H.subtype) M hM
  let T (q : G ⧸ H) := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : G ⧸ H => E) q).comp M.subtypeL
  obtain ⟨q, hq⟩ : ∃ q, T q ≠ 0 := by
    by_contra! h
    let : Nontrivial M := hMirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    apply hx
    apply Subtype.ext
    exact PiLp.ext fun q => DFunLike.congr_fun (h q) x
  let πq := π.comp (MulAut.conjNormal q.out).toMonoidHom
  have hirrq : IsTopologicallyIrreducible πq := by
    refine ⟨hirr.1, fun W hW hStable => hirr.2 W hW ?_⟩
    intro h x hx
    obtain ⟨k, rfl⟩ := (MulAut.conjNormal q.out : MulAut H).surjective h
    exact hStable k x hx
  let Tq : boundedIntertwiners ρ πq := ⟨T q, fun h x =>
    finiteIndexInducedAction_apply_subgroup H π h x q⟩
  have hρ (h : H) (x y : M) : ⟪ρ h x, ρ h y⟫_ℂ = ⟪x, y⟫_ℂ :=
    inner_finiteIndexInducedAction H π hunit (h : G) x y
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_nonzero_boundedIntertwiner
    ρ πq hρ (fun h => hunit (MulAut.conjNormal q.out h)) hMirr hirrq Tq hq
  exact ⟨q, e, he⟩

end Langlands.Archimedean

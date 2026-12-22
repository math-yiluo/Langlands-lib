import Langlands.Endoscopy.Rigid.LevelTransition

/-!
# The finite levels of `u` and the first cohomology of `u`

The levels `u_{E/F,n}(K)` of Kaletha's profinite group `u` (`Langlands.Endoscopy.Rigid.Gerbe`)
are finite, their transition maps compose, and any two levels have a common refinement
(`Langlands.Endoscopy.Rigid.LevelTransition`). From these facts a compactness argument reduces the vanishing of `H¹(Γ, u)` to the finite levels: a
continuous crossed homomorphism `c : Γ → u(K)` is principal as soon as each of its images in
`u_{E/F,n}(K)` is principal (`exists_eq_inv_mul_smul_of_levels`), and in particular as soon as
every level `i` has a level `j ≥ i` whose transition map kills `H¹(Γ, u_j)`
(`exists_eq_inv_mul_smul_of_transition`). This is the content of `H¹(Γ, u) = lim H¹(Γ, u_k)`
(Neukirch–Schmidt–Wingberg, Corollary 2.7.6) used in Kaletha's proof of Theorem 3.1.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace Level

instance nonempty : Nonempty (Level F K) :=
  ⟨⟨{ toOpenSubgroup := ⊤, isNormal' := ⟨fun _ _ _ => OpenSubgroup.mem_top _⟩ }, 1⟩⟩

end Level

section Limit

variable [IsGalois F K]

/-- A crossed homomorphism `c : Γ → u(K)` is principal when each of its images in the finite
levels `u_{E/F,n}(K)` is principal. The sets of compatible families in `∏ u_{E/F,n}(K)` that are
compatible below a level `k` and trivialize the image of `c` at `k` are closed, nonempty and
directed in the compact product; an element of their intersection trivializes `c`. -/
theorem exists_eq_inv_mul_smul_of_levels (c : (K ≃ₐ[F] K) → U F K)
    (hS : ∀ i : Level F K, ∃ y : LevelU i, ∀ σ, levelProj i (c σ) = y⁻¹ * σ • y) :
    ∃ x : U F K, ∀ σ, c σ = x⁻¹ * σ • x := by
  classical
  let D : Level F K → Set (∀ i : Level F K, LevelU i) := fun k =>
    {x | (∀ σ, levelProj k (c σ) = (x k)⁻¹ * σ • x k) ∧
      ∀ (l : Level F K) (h : l ≤ k), x l = transitionU h (x k)}
  have hne : ∀ k, (D k).Nonempty := by
    intro k
    obtain ⟨y, hy⟩ := hS k
    refine ⟨fun l => if h : l ≤ k then transitionU h y else 1, ?_, ?_⟩
    · intro σ
      simp only [Level.le_refl k, transitionU_self, dite_true]
      exact hy σ
    · intro l h
      simp only [h, Level.le_refl k, transitionU_self, dite_true]
  have hclosed : ∀ k, IsClosed (D k) := by
    intro k
    have e : D k = (fun x : ∀ i : Level F K, LevelU i => x k) ⁻¹'
        {y : LevelU k | ∀ σ, levelProj k (c σ) = y⁻¹ * σ • y} ∩
        ⋂ (l : Level F K), ⋂ (h : l ≤ k), {x | x l = transitionU h (x k)} := by
      ext x
      simp only [D, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [e]
    refine IsClosed.inter ?_ ?_
    · exact IsClosed.preimage (continuous_apply k) (isClosed_discrete _)
    · exact isClosed_iInter fun l => isClosed_iInter fun h =>
        isClosed_eq (continuous_apply l) (continuous_of_discreteTopology.comp (continuous_apply k))
  have hmono : ∀ k k' : Level F K, k ≤ k' → D k' ⊆ D k := by
    intro k k' hkk' x hx
    refine ⟨fun σ => ?_, fun l hl => ?_⟩
    · have h1 : levelProj k (c σ) = transitionU hkk' (levelProj k' (c σ)) :=
        ((c σ).property k k' hkk').symm
      rw [h1, hx.1 σ, map_mul, map_inv, transitionU_smul, ← hx.2 k hkk']
    · rw [hx.2 l (Level.refinement_trans hl hkk'), ← transitionU_comp hl hkk', ← hx.2 k hkk']
  have hdir : Directed (· ⊇ ·) D := fun k₁ k₂ =>
    ⟨Level.commonRefinement k₁ k₂, hmono _ _ (Level.le_commonRefinement_left k₁ k₂),
      hmono _ _ (Level.le_commonRefinement_right k₁ k₂)⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed D hdir hne
    (fun k => (hclosed k).isCompact) hclosed
  rw [Set.mem_iInter] at hx
  let xU : U F K := ⟨x, fun i j h => ((hx j).2 i h).symm⟩
  exact ⟨xU, fun σ => Subtype.ext (funext fun i => (hx i).1 σ)⟩

/-- **Reduction to the finite levels.** If every level `i` has a level `j ≥ i` whose transition
map `u_j → u_i` sends every locally constant crossed homomorphism to a principal one, then every
continuous crossed homomorphism `Γ → u(K)` is principal. -/
theorem exists_eq_inv_mul_smul_of_transition
    (hkill : ∀ i : Level F K, ∃ j : Level F K, ∃ h : i ≤ j, ∀ z : (K ≃ₐ[F] K) → LevelU j,
      IsLocallyConstant z → (∀ σ τ, z (σ * τ) = z σ * σ • z τ) →
        ∃ y : LevelU i, ∀ σ, transitionU h (z σ) = y⁻¹ * σ • y)
    (c : (K ≃ₐ[F] K) → U F K) (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * σ • c τ) :
    ∃ x : U F K, ∀ σ, c σ = x⁻¹ * σ • x := by
  refine exists_eq_inv_mul_smul_of_levels c fun i => ?_
  obtain ⟨j, h, hk⟩ := hkill i
  have hcont : Continuous (levelProj (F := F) (K := K) j) :=
    (continuous_apply j).comp continuous_subtype_val
  obtain ⟨y, hy⟩ := hk (fun σ => levelProj j (c σ))
    ((IsLocallyConstant.iff_continuous _).2 (hcont.comp hc))
    (fun σ τ => by rw [hcoc, map_mul]; rfl)
  refine ⟨y, fun σ => ?_⟩
  rw [← hy σ]
  exact ((c σ).property i j h).symm

end Limit

end Langlands.Endoscopy.Rigid

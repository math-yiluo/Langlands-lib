import Langlands.AlgebraicGeometry.AffineCechFunctionBaseChange
import Langlands.AlgebraicGeometry.AffineDeRhamFramePullback

/-! # Finite affine refinements on which line bundles have frames -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard

variable {X : Scheme.{u}}

/-- On a quasi-compact scheme, every affine open cover has a finite affine
refinement on whose charts each member of a finite family of line bundles has
a frame. -/
theorem exists_trivializingRefinement [CompactSpace X] (W : Scheme.AffineOpenCover.{u} X)
    {κ : Type*} [Finite κ] (L : κ → LineBundle X) :
    ∃ (V : Scheme.AffineOpenCover.{u} X) (β : V.I₀ → W.I₀), Finite V.I₀ ∧
      (∀ i, coverOpens V i ≤ coverOpens W (β i)) ∧ ∀ k, Nonempty (CoverTrivialization V (L k)) := by
  classical
  have hO : ∀ x : X, ∃ A : X.Opens, IsAffineOpen A ∧ x ∈ A ∧ A ≤ coverOpens W (W.idx x) ∧
      ∀ k, A ≤ (L k).trivializingOpen x := by
    intro x
    let O : X.Opens := coverOpens W (W.idx x) ⊓ ⨅ k, (L k).trivializingOpen x
    have hxO : x ∈ O := by
      refine ⟨W.covers x, ?_⟩
      change x ∈ ((⨅ k, (L k).trivializingOpen x : X.Opens) : Set X)
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.2 fun k => (L k).mem_trivializingOpen x
    obtain ⟨A, hA, hxA, hAO⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := O) hxO
    have hAO' : A ≤ O := hAO
    exact ⟨A, hA, hxA, hAO'.trans inf_le_left, fun k =>
      hAO'.trans (inf_le_right.trans (iInf_le (fun k => (L k).trivializingOpen x) k))⟩
  choose A hA hxA hAW hAL using hO
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X))
    (fun x => (A x).isOpen) (fun x _ => Set.mem_iUnion.2 ⟨x, hxA x⟩)
  have hc : ⨆ i : t, A i = ⊤ := by
    apply top_le_iff.mp
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxy⟩
  refine ⟨affineCoverOfOpens (fun i : t => A i) (fun i => hA i) hc, fun i : t => W.idx i.1,
    inferInstanceAs (Finite t), fun i : t => ?_, fun k => ⟨fun i : t => ?_⟩⟩
  · rw [coverOpens_affineCoverOfOpens]
    exact hAW i.1
  · exact (LocalFrame.ofIso ((L k).localTrivialization i.1)).restrict
      (by rw [coverOpens_affineCoverOfOpens]; exact hAL i.1 k)

section Involutions

/-- A frame of the pullback of a line bundle along an involution gives a frame
of the line bundle on the preimage. -/
def LocalFrame.ofInvolution (g : X ⟶ X) (hg : g ≫ g = 𝟙 X) {L : LineBundle X} {V : X.Opens}
    (e : LocalFrame ((LineBundle.pullback g).obj L) V) : LocalFrame L (g ⁻¹ᵁ V) :=
  (e.pullbackOn g le_rfl).mapIso ((Scheme.Modules.pullbackComp g g).app L.obj ≪≫
    eqToIso (by rw [hg]) ≪≫ (Scheme.Modules.pullbackId X).app L.obj)

/-- The composite of the selected powers of two involutions. -/
abbrev involutionWord (σ₁ σ₂ : X ⟶ X) (b : Bool × Bool) : X ⟶ X :=
  cond b.1 σ₁ (𝟙 X) ≫ cond b.2 σ₂ (𝟙 X)

/-- The corresponding word in two chart assignments. -/
abbrev chartWord {ι : Type*} (τ₁ τ₂ : ι → ι) (b : Bool × Bool) : ι → ι :=
  cond b.1 τ₁ id ∘ cond b.2 τ₂ id

variable (σ₁ σ₂ : X ⟶ X) (h₁ : σ₁ ≫ σ₁ = 𝟙 X) (h₂ : σ₂ ≫ σ₂ = 𝟙 X) (h₁₂ : σ₁ ≫ σ₂ = σ₂ ≫ σ₁)

include h₁ h₂ h₁₂ in
lemma involutionWord_involutive (b : Bool × Bool) :
    involutionWord σ₁ σ₂ b ≫ involutionWord σ₁ σ₂ b = 𝟙 X := by
  obtain ⟨b₁, b₂⟩ := b
  cases b₁ <;> cases b₂ <;> simp [involutionWord, h₁, h₂]
  calc σ₁ ≫ σ₂ ≫ σ₁ ≫ σ₂ = σ₁ ≫ (σ₂ ≫ σ₁) ≫ σ₂ := by simp only [Category.assoc]
    _ = σ₁ ≫ (σ₁ ≫ σ₂) ≫ σ₂ := by rw [h₁₂]
    _ = 𝟙 X := by simp only [Category.assoc, reassoc_of% h₁, h₂]

include h₁ in
lemma comp_involutionWord_fst (b : Bool × Bool) :
    σ₁ ≫ involutionWord σ₁ σ₂ (!b.1, b.2) = involutionWord σ₁ σ₂ b := by
  obtain ⟨b₁, b₂⟩ := b
  cases b₁ <;> simp [involutionWord, reassoc_of% h₁]

include h₂ h₁₂ in
lemma comp_involutionWord_snd (b : Bool × Bool) :
    σ₂ ≫ involutionWord σ₁ σ₂ (b.1, !b.2) = involutionWord σ₁ σ₂ b := by
  obtain ⟨b₁, b₂⟩ := b
  cases b₁ <;> cases b₂ <;> simp only [involutionWord, Bool.cond_true, Bool.cond_false, Bool.not_true,
    Bool.not_false, Category.id_comp, Category.comp_id]
  · exact h₂
  · rw [← Category.assoc, ← h₁₂, Category.assoc, h₂, Category.comp_id]
  · exact h₁₂.symm

end Involutions

section Symmetric

variable (W : Scheme.AffineOpenCover.{u} X)
  (σ₁ σ₂ : X ⟶ X) (h₁ : σ₁ ≫ σ₁ = 𝟙 X) (h₂ : σ₂ ≫ σ₂ = 𝟙 X) (h₁₂ : σ₁ ≫ σ₂ = σ₂ ≫ σ₁)
  (τ₁ τ₂ : W.I₀ → W.I₀) (hτ₁ : Function.Involutive τ₁) (hτ₂ : Function.Involutive τ₂)
  (hτ₁₂ : τ₁ ∘ τ₂ = τ₂ ∘ τ₁)
  (c₁ : ∀ j, coverOpens W j ≤ σ₁ ⁻¹ᵁ coverOpens W (τ₁ j))
  (c₂ : ∀ j, coverOpens W j ≤ σ₂ ⁻¹ᵁ coverOpens W (τ₂ j))

include h₁ h₂ c₁ c₂ in
/-- The preimage of a chart under a word in the involutions lies in the chart
given by the corresponding word in the chart assignments. -/
lemma involutionWord_preimage_le (b : Bool × Bool) (j : W.I₀) :
    involutionWord σ₁ σ₂ b ⁻¹ᵁ coverOpens W j ≤ coverOpens W (chartWord τ₁ τ₂ b j) := by
  have p₁ : ∀ j, σ₁ ⁻¹ᵁ coverOpens W j ≤ coverOpens W (τ₁ j) := fun j =>
    (σ₁.preimage_mono (c₁ j)).trans (by rw [← Scheme.Hom.comp_preimage, h₁, Scheme.Hom.id_preimage])
  have p₂ : ∀ j, σ₂ ⁻¹ᵁ coverOpens W j ≤ coverOpens W (τ₂ j) := fun j =>
    (σ₂.preimage_mono (c₂ j)).trans (by rw [← Scheme.Hom.comp_preimage, h₂, Scheme.Hom.id_preimage])
  obtain ⟨b₁, b₂⟩ := b
  rw [involutionWord, Scheme.Hom.comp_preimage]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.cond_true, Bool.cond_false, Scheme.Hom.id_preimage, chartWord,
      Function.comp_apply, id_eq]
  · exact le_rfl
  · exact p₂ j
  · exact p₁ j
  · exact (σ₁.preimage_mono (p₂ j)).trans (p₁ (τ₂ j))

variable [CompactSpace X]

include h₁ h₂ h₁₂ hτ₁ hτ₂ hτ₁₂ c₁ c₂ in
/-- A finite affine refinement on which a line bundle has frames, stable under
two commuting involutions with chart assignments compatible with the
refinement. -/
theorem exists_symmetricTrivializingRefinement (L : LineBundle X) :
    ∃ (V : Scheme.AffineOpenCover.{u} X) (ρ : V.I₀ → W.I₀) (τ₁' τ₂' : V.I₀ → V.I₀),
      Finite V.I₀ ∧ (∀ m, coverOpens V m ≤ coverOpens W (ρ m)) ∧
      (∀ m, coverOpens V m ≤ σ₁ ⁻¹ᵁ coverOpens V (τ₁' m)) ∧
      (∀ m, coverOpens V m ≤ σ₂ ⁻¹ᵁ coverOpens V (τ₂' m)) ∧
      ρ ∘ τ₁' = τ₁ ∘ ρ ∧ ρ ∘ τ₂' = τ₂ ∘ ρ ∧ Nonempty (CoverTrivialization V L) := by
  classical
  obtain ⟨V₀, β, hfin, hβ, hfr⟩ := exists_trivializingRefinement W
    (fun b : Bool × Bool => (LineBundle.pullback (involutionWord σ₁ σ₂ b)).obj L)
  let e := fun k => (hfr k).some
  have hinv := involutionWord_involutive σ₁ σ₂ h₁ h₂ h₁₂
  have hiso : ∀ b, IsIso (involutionWord σ₁ σ₂ b) := fun b => ⟨⟨_, hinv b, hinv b⟩⟩
  have hO : ∀ m : V₀.I₀ × (Bool × Bool),
      IsAffineOpen (involutionWord σ₁ σ₂ m.2 ⁻¹ᵁ coverOpens V₀ m.1) := fun m =>
    (isAffineOpen_opensRange (V₀.f m.1)).preimage_of_isIso _
  have hc : ⨆ m : V₀.I₀ × (Bool × Bool), involutionWord σ₁ σ₂ m.2 ⁻¹ᵁ coverOpens V₀ m.1 = ⊤ := by
    apply top_le_iff.mp
    intro x _
    refine Opens.mem_iSup.mpr ⟨(V₀.idx x, (false, false)), ?_⟩
    simp only [involutionWord, Bool.cond_false, Category.comp_id, Scheme.Hom.id_preimage]
    exact V₀.covers x
  have hρ₁ : (fun m : V₀.I₀ × (Bool × Bool) => chartWord τ₁ τ₂ m.2 (β m.1)) ∘
      (fun m : V₀.I₀ × (Bool × Bool) => (m.1, (!m.2.1, m.2.2))) =
      τ₁ ∘ (fun m : V₀.I₀ × (Bool × Bool) => chartWord τ₁ τ₂ m.2 (β m.1)) := by
    funext m
    obtain ⟨i, b₁, b₂⟩ := m
    cases b₁ <;> simp only [Function.comp_apply, chartWord, Bool.not_true, Bool.not_false,
      Bool.cond_true, Bool.cond_false, id_eq]
    exact (hτ₁ _).symm
  have hρ₂ : (fun m : V₀.I₀ × (Bool × Bool) => chartWord τ₁ τ₂ m.2 (β m.1)) ∘
      (fun m : V₀.I₀ × (Bool × Bool) => (m.1, (m.2.1, !m.2.2))) =
      τ₂ ∘ (fun m : V₀.I₀ × (Bool × Bool) => chartWord τ₁ τ₂ m.2 (β m.1)) := by
    funext m
    obtain ⟨i, b₁, b₂⟩ := m
    have hc' : ∀ x, τ₁ (τ₂ x) = τ₂ (τ₁ x) := fun x => congrFun hτ₁₂ x
    cases b₁ <;> cases b₂ <;> simp only [Function.comp_apply, chartWord, Bool.not_true,
      Bool.not_false, Bool.cond_true, Bool.cond_false, id_eq] <;>
      first | exact (hτ₂ _).symm | exact hc' _ | (rw [hc' (β i), hτ₂])
  refine ⟨affineCoverOfOpens (fun m : V₀.I₀ × (Bool × Bool) =>
      involutionWord σ₁ σ₂ m.2 ⁻¹ᵁ coverOpens V₀ m.1) hO hc,
    fun m : V₀.I₀ × (Bool × Bool) => chartWord τ₁ τ₂ m.2 (β m.1),
    fun m : V₀.I₀ × (Bool × Bool) => (m.1, (!m.2.1, m.2.2)),
    fun m : V₀.I₀ × (Bool × Bool) => (m.1, (m.2.1, !m.2.2)),
    inferInstanceAs (Finite (V₀.I₀ × (Bool × Bool))), fun m : V₀.I₀ × (Bool × Bool) => ?_,
    fun m : V₀.I₀ × (Bool × Bool) => ?_, fun m : V₀.I₀ × (Bool × Bool) => ?_,
    hρ₁, hρ₂, ⟨fun m : V₀.I₀ × (Bool × Bool) => ?_⟩⟩
  · rw [coverOpens_affineCoverOfOpens]
    exact ((involutionWord σ₁ σ₂ m.2).preimage_mono (hβ m.1)).trans
      (involutionWord_preimage_le W σ₁ σ₂ h₁ h₂ τ₁ τ₂ c₁ c₂ m.2 (β m.1))
  · rw [coverOpens_affineCoverOfOpens, coverOpens_affineCoverOfOpens, ← Scheme.Hom.comp_preimage,
      comp_involutionWord_fst σ₁ σ₂ h₁ m.2]
  · rw [coverOpens_affineCoverOfOpens, coverOpens_affineCoverOfOpens, ← Scheme.Hom.comp_preimage,
      comp_involutionWord_snd σ₁ σ₂ h₂ h₁₂ m.2]
  · exact (LocalFrame.ofInvolution (involutionWord σ₁ σ₂ m.2) (hinv m.2) (e m.2 m.1)).restrict
      (le_of_eq (coverOpens_affineCoverOfOpens _ hO hc m))

end Symmetric

end Langlands.AlgebraicGeometry.AffineCechDeRham

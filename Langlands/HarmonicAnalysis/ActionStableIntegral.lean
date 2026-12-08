import Langlands.HarmonicAnalysis.StableIntegral

/-! # Scalar integrals stabilized over compact open subgroups stable under a group action

A group `G` acts on the additive group `X` by additive automorphisms. A scalar integral
stabilizes relative to `G` if, beyond a compact open subgroup `Γ₀` of `G` and a compact
open additive subgroup `K₀` of `X`, every compact open additive subgroup `L ⊇ K₀` that is
stable under `Γ₀` gives the same, genuinely integrable, truncation. For a trivial action
this is `HasStableIntegral` together with the existence of a compact open subgroup of `G`;
so for a trivial action of a group that has a compact open subgroup it is
`HasStableIntegral`.
-/

noncomputable section

open MeasureTheory
open scoped Pointwise

namespace Langlands.HarmonicAnalysis

universe uX uG

/-- Any two thresholds `(Γ₀, K₀)` and `(Γ₁, K₁)` of `HasActionStableIntegral` have a common
admissible truncation: a compact open additive subgroup `L` of `X` containing `K₀` and
`K₁` and stable under `Γ₀` and under `Γ₁`. -/
def HasCommonAdmissibleTruncations (G : Type uG) (X : Type uX) [Group G] [TopologicalSpace G]
    [AddCommGroup X] [TopologicalSpace X] [DistribMulAction G X] : Prop :=
  ∀ Γ₀ Γ₁ : OpenSubgroup G, IsCompact (Γ₀ : Set G) → IsCompact (Γ₁ : Set G) →
    ∀ K₀ K₁ : OpenAddSubgroup X, IsCompact (K₀ : Set X) → IsCompact (K₁ : Set X) →
      ∃ L : OpenAddSubgroup X, IsCompact (L : Set X) ∧ K₀ ≤ L ∧ K₁ ≤ L ∧
        (∀ γ ∈ Γ₀, γ • (L : Set X) ⊆ L) ∧ (∀ γ ∈ Γ₁, γ • (L : Set X) ⊆ L)

variable {X : Type uX} [AddCommGroup X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [MeasurableSpace X]
variable (G : Type uG) [Group G] [TopologicalSpace G] [DistribMulAction G X]
variable {μ : Measure X} {f g : X → ℂ} {z w : ℂ}

/-- A scalar integral stabilizes relative to `G`: there are a compact open subgroup `Γ₀`
of `G` and a compact open additive subgroup `K₀` of `X` such that every compact open
additive subgroup `L` of `X` with `K₀ ≤ L` and `γ • L ⊆ L` for all `γ ∈ Γ₀` gives an
integrable truncation of `f` with integral `z`. -/
def HasActionStableIntegral (μ : Measure X) (f : X → ℂ) (z : ℂ) : Prop :=
  ∃ Γ₀ : OpenSubgroup G, IsCompact (Γ₀ : Set G) ∧
    ∃ K₀ : OpenAddSubgroup X, IsCompact (K₀ : Set X) ∧
      ∀ L : OpenAddSubgroup X, IsCompact (L : Set X) → K₀ ≤ L →
        (∀ γ ∈ Γ₀, γ • (L : Set X) ⊆ L) →
          IntegrableOn f (L : Set X) μ ∧ (∫ x in (L : Set X), f x ∂μ) = z

variable {G}

namespace HasActionStableIntegral

omit [IsTopologicalAddGroup X] in
/-- Under `HasCommonAdmissibleTruncations`, the stabilized value is unique: evaluate both
relations at a common admissible truncation. -/
theorem unique (hG : HasCommonAdmissibleTruncations G X)
    (hz : HasActionStableIntegral G μ f z) (hw : HasActionStableIntegral G μ f w) :
    z = w := by
  obtain ⟨Γ₀, hΓ₀, K₀, hK₀, hz⟩ := hz
  obtain ⟨Γ₁, hΓ₁, K₁, hK₁, hw⟩ := hw
  obtain ⟨L, hL, h₀, h₁, hs₀, hs₁⟩ := hG Γ₀ Γ₁ hΓ₀ hΓ₁ K₀ K₁ hK₀ hK₁
  exact (hz L hL h₀ hs₀).2.symm.trans (hw L hL h₁ hs₁).2

omit [IsTopologicalAddGroup X] in
/-- Pointwise equal functions have the same stabilized integrals. -/
theorem congr (hf : HasActionStableIntegral G μ f z) (hfg : ∀ x, f x = g x) :
    HasActionStableIntegral G μ g z := by
  have h : f = g := funext hfg
  exact h ▸ hf

omit [IsTopologicalAddGroup X] in
/-- Scalar multiples keep the thresholds. -/
theorem smul (hf : HasActionStableIntegral G μ f z) (c : ℂ) :
    HasActionStableIntegral G μ (c • f) (c • z) := by
  obtain ⟨Γ₀, hΓ₀, K₀, hK₀, hf⟩ := hf
  refine ⟨Γ₀, hΓ₀, K₀, hK₀, fun L hL hKL hs => ?_⟩
  obtain ⟨hfi, hfv⟩ := hf L hL hKL hs
  refine ⟨hfi.smul c, ?_⟩
  change (∫ x in (L : Set X), c • f x ∂μ) = c • z
  rw [integral_smul, hfv]

omit [IsTopologicalAddGroup X] in
/-- The zero function, given one compact open subgroup of `G` and one compact open
additive subgroup of `X`. -/
theorem zero (hG : ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G))
    (hX : ∃ K : OpenAddSubgroup X, IsCompact (K : Set X)) :
    HasActionStableIntegral G μ (0 : X → ℂ) 0 := by
  obtain ⟨Γ, hΓ⟩ := hG
  obtain ⟨K, hK⟩ := hX
  exact ⟨Γ, hΓ, K, hK, fun _ _ _ _ => ⟨integrable_zero _ _ _, by simp⟩⟩

/-- Sums, when any two compact open subgroups of `G` lie in a third: a truncation stable
under the common upper bound is stable under both thresholds. -/
theorem add
    (hdir : ∀ Γ₀ Γ₁ : OpenSubgroup G, IsCompact (Γ₀ : Set G) → IsCompact (Γ₁ : Set G) →
      ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G) ∧ Γ₀ ≤ Γ ∧ Γ₁ ≤ Γ)
    (hf : HasActionStableIntegral G μ f z) (hg : HasActionStableIntegral G μ g w) :
    HasActionStableIntegral G μ (f + g) (z + w) := by
  obtain ⟨Γ₀, hΓ₀, K₀, hK₀, hf⟩ := hf
  obtain ⟨Γ₁, hΓ₁, K₁, hK₁, hg⟩ := hg
  obtain ⟨Γ, hΓ, h₀, h₁⟩ := hdir Γ₀ Γ₁ hΓ₀ hΓ₁
  refine ⟨Γ, hΓ, K₀ ⊔ K₁, isCompact_sup_openAddSubgroup K₀ K₁ hK₀ hK₁, ?_⟩
  intro L hL hKL hs
  obtain ⟨hfi, hfv⟩ := hf L hL (le_sup_left.trans hKL) fun γ hγ => hs γ (h₀ hγ)
  obtain ⟨hgi, hgv⟩ := hg L hL (le_sup_right.trans hKL) fun γ hγ => hs γ (h₁ hγ)
  refine ⟨hfi.add hgi, ?_⟩
  change (∫ x in (L : Set X), f x + g x ∂μ) = z + w
  rw [integral_add hfi hgi, hfv, hgv]

end HasActionStableIntegral

omit [IsTopologicalAddGroup X] in
/-- A published stable integral stabilizes relative to any group with a compact open
subgroup: keep the additive threshold and add any compact open subgroup of `G`. -/
theorem HasStableIntegral.hasActionStableIntegral
    (hG : ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G)) (h : HasStableIntegral μ f z) :
    HasActionStableIntegral G μ f z := by
  obtain ⟨Γ, hΓ⟩ := hG
  obtain ⟨K, hK, h⟩ := h
  exact ⟨Γ, hΓ, K, hK, fun L hL hKL _ => h L hL hKL⟩

omit [IsTopologicalAddGroup X] in
/-- For a trivial action of a group with a compact open subgroup, stabilization relative
to the group is the published `HasStableIntegral`: every additive subgroup is stable. -/
theorem hasActionStableIntegral_iff_of_trivial
    (htriv : ∀ (γ : G) (x : X), γ • x = x)
    (hG : ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G)) :
    HasActionStableIntegral G μ f z ↔ HasStableIntegral μ f z := by
  refine ⟨fun h => ?_, HasStableIntegral.hasActionStableIntegral hG⟩
  obtain ⟨Γ₀, -, K₀, hK₀, h⟩ := h
  refine ⟨K₀, hK₀, fun L hL hKL => h L hL hKL fun γ _ => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change γ • x ∈ (L : Set X)
  rw [htriv γ x]
  exact hx

omit [IsTopologicalAddGroup X] in
/-- For a trivial action of an arbitrary group, stabilization relative to the group is the
published `HasStableIntegral` together with the existence of a compact open subgroup of
the group, which the first threshold of `HasActionStableIntegral` requires. -/
theorem hasActionStableIntegral_iff_and_of_trivial
    (htriv : ∀ (γ : G) (x : X), γ • x = x) :
    HasActionStableIntegral G μ f z ↔
      HasStableIntegral μ f z ∧ ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G) := by
  constructor
  · intro h
    have hG : ∃ Γ : OpenSubgroup G, IsCompact (Γ : Set G) :=
      let ⟨Γ₀, hΓ₀, _⟩ := h
      ⟨Γ₀, hΓ₀⟩
    exact ⟨(hasActionStableIntegral_iff_of_trivial htriv hG).1 h, hG⟩
  · rintro ⟨h, hG⟩
    exact HasStableIntegral.hasActionStableIntegral hG h

omit [IsTopologicalAddGroup X] in
/-- A subsingleton group acts trivially and is itself a compact open subgroup, so
stabilization relative to it is the published `HasStableIntegral`. -/
theorem hasActionStableIntegral_iff_of_subsingleton [Subsingleton G] :
    HasActionStableIntegral G μ f z ↔ HasStableIntegral μ f z :=
  hasActionStableIntegral_iff_of_trivial
    (fun γ x => by rw [Subsingleton.elim γ 1, one_smul])
    ⟨⊤, Set.subsingleton_of_subsingleton.isCompact⟩

end Langlands.HarmonicAnalysis

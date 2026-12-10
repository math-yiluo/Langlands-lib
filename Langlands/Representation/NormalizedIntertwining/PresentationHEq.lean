import Langlands.Representation.NormalizedIntertwining.PermutedDataTransport

/-!
# Restricted normalized presentations along equal data

Restricted normalized presentations of `N(σ, π, ·)` transport along an equality of block shapes
with heterogeneously equal blocks, permutations and parameter maps, keeping numerators
(heterogeneously) and denominators.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {κ : Type} [Fintype κ]

/-- A restricted normalized presentation for equal data. -/
theorem exists_restrictedPresentation_heq
    {B₁ B₂ : BlockShape N} (hB : B₁ = B₂)
    {π₁ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B₁}
    {π₂ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B₂} (hπ : HEq π₁ π₂)
    {σ₁ : Equiv.Perm (Fin B₁.length)} {σ₂ : Equiv.Perm (Fin B₂.length)} (hσ : HEq σ₁ σ₂)
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} (hθ : HEq θ₁ θ₂)
    (P₁ : RationalFamily π₁ (permutedBlocks σ₁ π₁) θ₁ (fun t => permutedParameter σ₁ (θ₁ t)))
    (h₁ : IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ₁ π₁) θ₁ P₁) :
    ∃ P₂ : RationalFamily π₂ (permutedBlocks σ₂ π₂) θ₂ (fun t => permutedParameter σ₂ (θ₂ t)),
      IsRestrictedPresentation (IsNormalizedPresentation F ψ ν σ₂ π₂) θ₂ P₂ ∧ HEq P₁ P₂ := by
  subst hB
  cases hπ
  cases hσ
  cases hθ
  exact ⟨P₁, h₁, HEq.rfl⟩

/-- Heterogeneously equal families have equal denominators and heterogeneously equal
numerators on heterogeneously equal arguments. -/
theorem RationalFamily.heq_num
    {B₁ B₂ B₁' B₂' : BlockShape N} (hB : B₁ = B₂) (hB' : B₁' = B₂')
    {π₁ : Blocks.{uF, uV} F.canonicalTopologicalData B₁}
    {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂} (hπ : HEq π₁ π₂)
    {π₁' : Blocks.{uF, uV} F.canonicalTopologicalData B₁'}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ' : HEq π₁' π₂')
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} (hθ : HEq θ₁ θ₂)
    {θ₁' : (κ → ℂ) → Fin B₁'.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ}
    (hθ' : HEq θ₁' θ₂')
    {P₁ : RationalFamily π₁ π₁' θ₁ θ₁'} {P₂ : RationalFamily π₂ π₂' θ₂ θ₂'} (hP : HEq P₁ P₂)
    (t : κ → ℂ) {x₁ : induced F.canonicalTopologicalData B₁ π₁ (θ₁ t)}
    {x₂ : induced F.canonicalTopologicalData B₂ π₂ (θ₂ t)} (hx : HEq x₁ x₂) :
    P₁.denAt t = P₂.denAt t ∧ HEq (P₁.num t x₁) (P₂.num t x₂) := by
  subst hB hB'
  cases hπ
  cases hπ'
  cases hθ
  cases hθ'
  cases hP
  cases hx
  exact ⟨rfl, HEq.rfl⟩

/-- A rational family transports to equal target data. -/
theorem RationalFamily.exists_heq_target {B₁ B₂ B₂' : BlockShape N}
    {π₁ : Blocks.{uF, uV} F.canonicalTopologicalData B₁}
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ}
    (hB : B₂ = B₂') {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ : HEq π₂ π₂')
    {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ} (hθ : HEq θ₂ θ₂')
    (M : RationalFamily π₁ π₂ θ₁ θ₂) :
    ∃ M' : RationalFamily π₁ π₂' θ₁ θ₂', HEq M M' := by
  subst hB
  cases hπ
  cases hθ
  exact ⟨M, HEq.rfl⟩

section Transport

variable {B₀ B₁ B₂ B₁' B₂' : BlockShape N}
  {π₀ : Blocks.{uF, uV} F.canonicalTopologicalData B₀} {θ₀ : (κ → ℂ) → Fin B₀.length → ℂ}

/-- A cleared composition identity transports along equal intermediate and target data. -/
theorem cleared_comp_heq (h₁ : B₁ = B₁') (h₂ : B₂ = B₂')
    {π₁ : Blocks.{uF, uV} F.canonicalTopologicalData B₁}
    {π₁' : Blocks.{uF, uV} F.canonicalTopologicalData B₁'} (hπ₁ : HEq π₁ π₁')
    {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ₂ : HEq π₂ π₂')
    {θ₁ : (κ → ℂ) → Fin B₁.length → ℂ} {θ₁' : (κ → ℂ) → Fin B₁'.length → ℂ} (hθ₁ : HEq θ₁ θ₁')
    {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ} (hθ₂ : HEq θ₂ θ₂')
    {X : RationalFamily π₀ π₁ θ₀ θ₁} {X' : RationalFamily π₀ π₁' θ₀ θ₁'} (hX : HEq X X')
    {Y : RationalFamily π₁ π₂ θ₁ θ₂} {Y' : RationalFamily π₁' π₂' θ₁' θ₂'} (hY : HEq Y Y')
    {Z : RationalFamily π₀ π₂ θ₀ θ₂} {Z' : RationalFamily π₀ π₂' θ₀ θ₂'} (hZ : HEq Z Z')
    (t : κ → ℂ)
    (h : Z.denAt t • (Y.num t).comp (X.num t) = (X.denAt t * Y.denAt t) • Z.num t) :
    Z'.denAt t • (Y'.num t).comp (X'.num t) = (X'.denAt t * Y'.denAt t) • Z'.num t := by
  subst h₁ h₂
  cases hπ₁
  cases hπ₂
  cases hθ₁
  cases hθ₂
  cases hX
  cases hY
  cases hZ
  exact h

variable {C C' : BlockShape N}

/-- Range statements transport along equal target and source data of the embeddings. -/
theorem range_num_heq (h₂ : B₂ = B₂') (hC : C = C')
    {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ₂ : HEq π₂ π₂')
    {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ} (hθ₂ : HEq θ₂ θ₂')
    {J : Blocks.{uF, uV} F.canonicalTopologicalData C}
    {J' : Blocks.{uF, uV} F.canonicalTopologicalData C'} (hJ : HEq J J')
    {μ : (κ → ℂ) → Fin C.length → ℂ} {μ' : (κ → ℂ) → Fin C'.length → ℂ} (hμ : HEq μ μ')
    {Z : RationalFamily π₀ π₂ θ₀ θ₂} {Z' : RationalFamily π₀ π₂' θ₀ θ₂'} (hZ : HEq Z Z')
    (E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t) π₂ (θ₂ t))
    (E' : ∀ t, InducedMap F.canonicalTopologicalData C' J' (μ' t) π₂' (θ₂' t))
    (hE : ∀ t g g', HEq g g' → HEq (E t g) (E' t g'))
    (hrange : ∀ t f, ∃ g, Z.num t f = E t g) :
    ∀ t f, ∃ g', Z'.num t f = E' t g' := by
  subst h₂ hC
  cases hπ₂
  cases hθ₂
  cases hJ
  cases hμ
  cases hZ
  intro t f
  obtain ⟨g, hg⟩ := hrange t f
  exact ⟨g, hg.trans (eq_of_heq (hE t g g HEq.rfl))⟩

/-- The value statement transports likewise. -/
theorem range_value_heq (h₂ : B₂ = B₂') (hC : C = C')
    {π₂ : Blocks.{uF, uV} F.canonicalTopologicalData B₂}
    {π₂' : Blocks.{uF, uV} F.canonicalTopologicalData B₂'} (hπ₂ : HEq π₂ π₂')
    {θ₂ : (κ → ℂ) → Fin B₂.length → ℂ} {θ₂' : (κ → ℂ) → Fin B₂'.length → ℂ} (hθ₂ : HEq θ₂ θ₂')
    {J : Blocks.{uF, uV} F.canonicalTopologicalData C}
    {J' : Blocks.{uF, uV} F.canonicalTopologicalData C'} (hJ : HEq J J')
    {μ : (κ → ℂ) → Fin C.length → ℂ} {μ' : (κ → ℂ) → Fin C'.length → ℂ} (hμ : HEq μ μ')
    {Z : RationalFamily π₀ π₂ θ₀ θ₂} {Z' : RationalFamily π₀ π₂' θ₀ θ₂'} (hZ : HEq Z Z')
    (E : ∀ t, InducedMap F.canonicalTopologicalData C J (μ t) π₂ (θ₂ t))
    (E' : ∀ t, InducedMap F.canonicalTopologicalData C' J' (μ' t) π₂' (θ₂' t))
    (hE : ∀ t g g', HEq g g' → HEq (E t g) (E' t g')) (t₀ : κ → ℂ)
    (hrange : ∀ g, ∃ f, Z.value t₀ f = E t₀ g) :
    ∀ g', ∃ f, Z'.value t₀ f = E' t₀ g' := by
  subst h₂ hC
  cases hπ₂
  cases hθ₂
  cases hJ
  cases hμ
  cases hZ
  intro g
  obtain ⟨f, hf⟩ := hrange g
  exact ⟨f, hf.trans (eq_of_heq (hE t₀ g g HEq.rfl))⟩

end Transport

end Langlands.NormalizedIntertwining

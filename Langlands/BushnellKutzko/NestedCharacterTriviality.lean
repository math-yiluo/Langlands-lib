import Langlands.BushnellKutzko.RelativeUnitConjugateGeneration
import Langlands.BushnellKutzko.BetaExtension
import Langlands.BushnellKutzko.ZeroDepthCharacterStepLemmas

/-! # Characters of `U¹(𝔅₂) J¹(β, 𝔄₁)` invariant under `B^×` -/

open ValuativeRel

noncomputable section

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- A homomorphism on `U¹(𝔅₂) ⊔ J`, where `J ⊇ U¹(𝔅₁)`, which is trivial on `J` and invariant
under conjugation by `B^×` wherever both sides are defined, is trivial. -/
theorem sup_character_eq_one (L₁ L₂ : LatticeChain 𝒪[F] F V) {β : A}
    (hβ : IsField (elementAlgebra β))
    (hn₁ : letI := hβ.toField; ∀ u : (elementAlgebra β)ˣ,
      subfieldUnits F (elementAlgebra β) V u ∈ L₁.stabilizer)
    (hn₂ : letI := hβ.toField; ∀ u : (elementAlgebra β)ˣ,
      subfieldUnits F (elementAlgebra β) V u ∈ L₂.stabilizer)
    (href : ∀ i, ∃ j, L₂.lattice j = L₁.lattice i) {J : Subgroup G}
    (hUJ : relativeUnitFiltration L₁ β 1 ≤ J) {M : Type*} [Group M]
    (χ : (relativeUnitFiltration L₂ β 1 ⊔ J : Subgroup G) →* M)
    (hJ : ∀ x : (relativeUnitFiltration L₂ β 1 ⊔ J : Subgroup G), (x : G) ∈ J → χ x = 1)
    (hinv : ∀ y ∈ centralizerUnitGroup β, ∀ x : (relativeUnitFiltration L₂ β 1 ⊔ J : Subgroup G),
      ∀ hx : y * x * y⁻¹ ∈ relativeUnitFiltration L₂ β 1 ⊔ J, χ ⟨_, hx⟩ = χ x)
    (x : (relativeUnitFiltration L₂ β 1 ⊔ J : Subgroup G)) : χ x = 1 := by
  have hU : ∀ g (hg : g ∈ relativeUnitFiltration L₂ β 1), χ ⟨g, Subgroup.mem_sup_left hg⟩ = 1 := by
    intro g hg
    refine apply_eq_one_of_conj_mem L₁ L₂ hβ hn₁ hn₂ href le_sup_left χ ?_ hg
    rintro z hz ⟨y, hy, hyz⟩
    have hq : y * z * y⁻¹ ∈ relativeUnitFiltration L₂ β 1 ⊔ J :=
      Subgroup.mem_sup_right (hUJ hyz)
    have h := hinv y hy ⟨z, Subgroup.mem_sup_left hz⟩ hq
    rw [← h]
    exact hJ _ (hUJ hyz)
  have hle : relativeUnitFiltration L₂ β 1 ⊔ J ≤
      χ.ker.map (relativeUnitFiltration L₂ β 1 ⊔ J).subtype := by
    refine sup_le (fun g hg => ⟨⟨g, Subgroup.mem_sup_left hg⟩, hU g hg, rfl⟩) ?_
    intro g hg
    exact ⟨⟨g, Subgroup.mem_sup_right hg⟩, hJ ⟨g, Subgroup.mem_sup_right hg⟩ hg, rfl⟩
  obtain ⟨k, hk, hkx⟩ := hle x.2
  have : k = x := Subtype.ext hkx
  rw [← this]
  exact hk

/-- **Triviality of `B^×`-invariant characters of `U¹(𝔅₂) J¹(β, 𝔄₁)`.** Let `[𝔄₁, n₁, r₁, β]`
and `[𝔄₂, n₂, r₂, β]` be simple strata with the same `β`, every lattice of the chain of `𝔄₁`
being a lattice of the chain of `𝔄₂`, and let `Q = U¹(𝔅₂) J¹(β, 𝔄₁)` be the subgroup generated
by `U¹(𝔅₂)` and `J¹(β, 𝔄₁)`. A homomorphism `χ` from `Q` which is trivial on `J¹(β, 𝔄₁)` and
satisfies `χ(y x y⁻¹) = χ(x)` whenever `y ∈ B^×` and both `x` and `y x y⁻¹` lie in `Q` is
trivial. -/
theorem nested_character_eq_one (S₁ S₂ : Stratum 𝒪[F] F V) (hb : S₂.b = S₁.b)
    (hS₁ : S₁.IsSimple) (hS₂ : S₂.IsSimple)
    (href : ∀ i : ℤ, ∃ j : ℤ, S₂.chain.lattice j = S₁.chain.lattice i)
    (q₁ : S₁.DefiningSequenceChoice) {M : Type*} [Group M]
    (χ : (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Subgroup G) →* M)
    (hJ : ∀ x : (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Subgroup G),
      (x : G) ∈ simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 → χ x = 1)
    (hinv : ∀ y ∈ centralizerUnitGroup S₁.b, ∀ x : (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Subgroup G),
      ∀ hx : y * x * y⁻¹ ∈ relativeUnitFiltration S₂.chain S₁.b 1 ⊔
        simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1, χ ⟨_, hx⟩ = χ x)
    (x : (relativeUnitFiltration S₂.chain S₁.b 1 ⊔
      simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1 : Subgroup G)) : χ x = 1 := by
  obtain ⟨⟨hβ, hn₁⟩, -⟩ := hS₁.1
  have hn₂ : letI := hβ.toField; ∀ u : (elementAlgebra S₁.b)ˣ,
      subfieldUnits F (elementAlgebra S₁.b) V u ∈ S₂.chain.stabilizer := by
    obtain ⟨L₂, n₂, r₂, b₂, h₁, h₂⟩ := S₂
    simp only at hb href ⊢
    subst hb
    obtain ⟨⟨hβ₂, hn₂⟩, -⟩ := hS₂.1
    exact hn₂
  exact sup_character_eq_one S₁.chain S₂.chain hβ hn₁ hn₂ href
    (relativeUnitFiltration_le_simpleJGroup S₁.chain S₁.n S₁.b q₁.tail 1) χ hJ hinv x

end Langlands.BushnellKutzko

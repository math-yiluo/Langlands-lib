import Langlands.BushnellKutzko.PositiveDepthTypeIntertwiningDimensionProof
import Langlands.BushnellKutzko.ZeroDepthCharacterStepLemmas

/-! # Intertwining and group structure of a simple type of kind (a) -/

noncomputable section

open ValuativeRel IsLocalRing
open scoped Pointwise

namespace Langlands.BushnellKutzko

universe uF uV uW uM uN

section Restriction

variable {G : Type*} [Group G] {J K : Subgroup G} {M : Type uM} [AddCommGroup M] [Module ℂ M]

/-- An element intertwining a representation of `J` intertwines its restriction to a subgroup
`K ≤ J`. -/
theorem mem_representationSelfIntertwining_comp_inclusion (h : K ≤ J)
    {ρ : Representation ℂ J M} {y : G} (hy : y ∈ representationSelfIntertwining ρ) :
    y ∈ representationSelfIntertwining (ρ.comp (Subgroup.inclusion h)) := by
  obtain ⟨f, hf⟩ := hy
  refine ⟨intertwiningSpaceRestrict h ρ y f, fun h0 => hf ?_⟩
  exact Representation.IntertwiningMap.ext
    (congrArg (fun T : intertwiningSpace (ρ.comp (Subgroup.inclusion h))
      (ρ.comp (Subgroup.inclusion h)) y => T.toLinearMap) h0)

end Restriction

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "G" => (Module.End F V)ˣ

set_option maxHeartbeats 1600000 in
/-- **BK93 (5.5.10)(a), (5.3.2), (3.1.14) and (3.1.15).** Let `(J, ρ)` be a pair exhibited as
a simple type by data `(S, q, e)` of kind (a), with `E = F[β]`, `𝓛_E` the `𝔬_E`-lattice
chain of `𝔅_β` and `U = U(𝔅_β)`. Then `S` is simple with `S.r = 0`, `e` is the period of
`𝓛_E`, and there are an irreducible cuspidal representation `σ₀` of `GL_f(k_E)`, bases `b` of
the layers of `𝓛_E` and the corresponding layer reduction `φ` of `U`, such that, writing
`τ = (σ₀ ⊗ ⋯ ⊗ σ₀) ∘ φ`:
* `J = J(β, 𝔄)`;
* an element of `B_β^×` intertwines `ρ` if and only if it intertwines `τ`;
* every element of `I_G(ρ)` is `j c j'` with `j, j' ∈ J` and `c ∈ B_β^× ∩ I_G(ρ)`;
* every element of `J` is `u x` with `u ∈ U` and `x ∈ U¹(𝔄)`;
* `U ≤ J`, and the normalizer `𝔎(𝔅_β)` of the chain in `B_β^×` normalizes `J`. -/
theorem simpleTypeData_intertwining {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {ψF : AddChar F ℂ} {S : Stratum 𝒪[F] F V} {q : S.DefiningSequenceChoice} {e : ℕ}
    {J : Subgroup G} {ρ : Representation ℂ J W} (h : IsSimpleTypeData ψF S q e ρ) :
    ∃ hS : S.IsSimple, S.r = 0 ∧
    letI := hS.1.1.fst.toField
    haveI : FiniteDimensional F (elementAlgebra S.b) :=
      S.chain.finiteDimensional_subfield (elementAlgebra S.b)
    haveI := subfieldIntegers_isDiscreteValuationRing F (elementAlgebra S.b)
    let 𝓛E := S.chain.subfieldChain (elementAlgebra S.b) hS.1.1.snd
    let kE := ResidueField (subfieldIntegers F (elementAlgebra S.b))
    let U := relativeUnitFiltration S.chain S.b 0
    e = 𝓛E.period ∧
    ∃ (f d : ℕ) (σ₀ : Representation ℂ (GeneralLinear f kE) (Fin d → ℂ)),
      σ₀.IsIrreducible ∧ FiniteGeneralLinear.IsCuspidal σ₀ ∧
    ∃ (b : ∀ i : Fin e, Module.Basis (Fin f) kE (𝓛E.Layer ((i : ℕ) : ℤ)))
      (φ : U →* (Fin e → GeneralLinear f kE)),
      IsLayerReduction 𝓛E U (fun _ hu i _ hv => S.chain.apply_mem_lattice_of_mem_unitFiltration
        hu.2 i hv) b φ ∧
      J = simpleJ S.chain S.n S.b q.tail ∧
      (∀ c ∈ centralizerUnitGroup S.b, c ∈ representationSelfIntertwining ρ ↔
        c ∈ representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ)) ∧
      (∀ g ∈ representationSelfIntertwining ρ, ∃ j ∈ J, ∃ c ∈ centralizerUnitGroup S.b,
        ∃ j' ∈ J, c ∈ representationSelfIntertwining ρ ∧ g = j * c * j') ∧
      (∀ j ∈ J, ∃ u ∈ U, ∃ x ∈ S.chain.unitFiltration 1, j = u * x) ∧
      U ≤ J ∧ relativeOrderNormalizer S.chain S.b ≤ Subgroup.normalizer (J : Set G) := by
  obtain ⟨hψ, hr, _, hS, hp, θ, hθ, dη, η, hη, dκ, κ, hκ, f, d, σ₀, hσ₀, hc,
    b, φ, hφ, dσ, σ, _, hσtriv, ⟨hσeq⟩, hpair⟩ := h
  let E := elementAlgebra S.b
  let : Field E := hS.1.1.fst.toField
  let : FiniteDimensional F E := S.chain.finiteDimensional_subfield E
  let : IsDiscreteValuationRing (subfieldIntegers F E) :=
    subfieldIntegers_isDiscreteValuationRing F E
  refine ⟨hS, hr, hp, f, d, σ₀, hσ₀, hc, b, φ, hφ, ?_⟩
  have hI := hpair.selfIntertwining_eq
  obtain ⟨rfl, -⟩ := hpair
  obtain ⟨hSurj, -⟩ := relativeLevelZeroIntertwining S hS e f hp σ₀ hσ₀ hc b φ hφ
  let incl := Subgroup.inclusion (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail)
  have hτirr : Representation.IsIrreducible ((tensorPowerRepresentation σ₀ e).comp φ) :=
    Induction.isIrreducible_comp_of_surjective _ _ hSurj
      (LevelZeroIntertwining.isIrreducible_tensorPower σ₀ hσ₀ e)
  have hI' : Representation.IsIrreducible (σ.comp incl) :=
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv hσeq).2 hτirr
  have hσIrr : σ.IsIrreducible :=
    FiniteRepresentation.SplitDegree.isIrreducible_of_comp σ incl hI'
  obtain ⟨hTw, hDim, _⟩ := betaExtensionTwist F V ψF hψ S hr hS q θ hθ _ η hη _ κ hκ _ σ hσIrr
    hσtriv
  have hτ (c : G) : c ∈ representationSelfIntertwining (σ.comp incl) ↔
      c ∈ representationSelfIntertwining ((tensorPowerRepresentation σ₀ e).comp φ) :=
    ⟨selfIntertwines_of_equiv hσeq, selfIntertwines_of_equiv hσeq.symm⟩
  have hback (c : G) (hcB : c ∈ centralizerUnitGroup S.b)
      (hcI : c ∈ representationSelfIntertwining (σ.comp incl)) :
      c ∈ representationSelfIntertwining ρ := by
    rw [hI, hTw]
    exact ⟨c, ⟨1, one_mem _, c, ⟨hcB, hcI⟩, one_mul c⟩, 1, one_mem _, mul_one c⟩
  refine ⟨rfl, ?_, ?_, ?_, relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail,
    ((simpleStratumGroupProperties F V S hr hS q).2.2.1 0).2⟩
  · intro c hcB
    refine ⟨fun hc => ?_, fun hc => hback c hcB ((hτ c).2 hc)⟩
    rw [hI] at hc
    obtain ⟨T, hT⟩ := hc
    have h1 : 0 < Module.finrank ℂ (intertwiningSpace (κ.tprod σ) (κ.tprod σ) c) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨T, hT⟩
    rw [hDim c hcB] at h1
    obtain ⟨T', hT'⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h1
    exact (hτ c).1 (mem_representationSelfIntertwining_comp_inclusion
      (relativeUnitFiltration_le_simpleJ S.chain S.n S.b q.tail) ⟨T', hT'⟩)
  · intro g hg
    rw [hI, hTw] at hg
    obtain ⟨_, ⟨j, hj, c, ⟨hcB, hcI⟩, rfl⟩, j', hj', rfl⟩ := hg
    exact ⟨j, hj, c, hcB, j', hj', hback c hcB hcI, rfl⟩
  · intro j hj
    obtain ⟨u, hu, x, hx, rfl⟩ := exists_relativeUnit_mul_simpleJGroup_one S hr hS q hj
    exact ⟨u, hu, x, simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 1 hx, rfl⟩

end Langlands.BushnellKutzko

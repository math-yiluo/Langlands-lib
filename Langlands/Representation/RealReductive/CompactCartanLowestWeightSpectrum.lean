import Langlands.Representation.RealReductive.CartanInvolutionQuotient
import Langlands.Representation.RealReductive.CompactCartanLowestWeightHilbert
import Langlands.Representation.RealReductive.CompactCartanWeightSubquotient

/-! # The compact Cartan weight spectrum of the lowest weight factor -/

noncomputable section

open Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- The compact Cartan weight spaces span the module, and each occurring
weight is the base weight plus a finite sum of roots from `Δ`. -/
def HasPositiveRootShiftWeights {V : Type w} [AddCommGroup V] [Module ℂ V]
    (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (η₀ : 𝔱 →ₗ[ℝ] ℂ)
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace d η) = ⊤ ∧
    ∀ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace d η ≠ ⊥ →
      ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧ η = η₀ + roots.sum

/-- The finite-dimensional irreducible Hilbert factor has compact Cartan
weights at positive-root shifts of `-2ρ`. A compatible linear Cartan
involution preserves its lowest weight line. -/
theorem exists_hilbertLowestWeightRepresentation_with_weights_and_involution
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∃ F : HilbertRepresentation.{v, w} G, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
      ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
        (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
        IsHarishChandraModuleOf R F.toFrechet ρ d ∧
        ∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
          R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) d ∧
          R.compactCartanWeightSpace d (-(2 • rho Δ)) = ℂ ∙ f ∧
          (∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0) ∧
          ∃ (J : Module.End ℂ (harishChandraSpace R F.toFrechet)) (ε : ℂ),
            R.IsCartanInvolutionOn d J ∧ ε * ε = 1 ∧ J f = ε • f := by
  classical
  let q := (R.positiveRootsFinset h𝔱 hΔ).card
  let η₀ := -(2 • rho Δ)
  let ρ := R.exteriorAdjoint q
  let d := R.exteriorAdjointLieHom q
  let hd := R.hasDerivAt_exteriorAdjoint_exp_coefficient q
  obtain ⟨f, hf, hw, hn⟩ := R.exists_lowestWeightVector_exteriorAdjoint h𝔱 hΔ
  let S := FiniteVectors.orbitSubrepresentation ρ f
  let z : S.toSubmodule := ⟨f, FiniteVectors.self_mem_orbitSpan ρ f⟩
  let dS := R.subrepresentationLieActionOfExpDerivative d hd S
  obtain ⟨ι, _, b, wt, hb, hshift, hbottom⟩ := R.exists_exteriorAdjointWeightBasis h𝔱 hΔ
  let : FiniteDimensional ℂ (⋀[ℂ]^q R.complexLieAlgebra) := Module.Finite.of_basis b
  have hJ : R.IsCartanInvolutionOn d (R.exteriorCartan q) :=
    ⟨R.exteriorCartan_involutive q, R.exteriorCartan_exteriorAdjointLieHom q⟩
  have hfw₀ : f ∈ R.compactCartanWeightSpace d η₀ := R.mem_compactCartanWeightSpace.mpr hw
  obtain ⟨V, _, _, _, ρV, dV, p, JV, ε, hi, hcV, hdV, hpz, hp, hpLie, hJV, hε, hJVz⟩ :=
    R.exists_irreducibleQuotientOfOrbitSpan_withCartanInvolution b wt h𝔱 d
      (R.continuous_exteriorAdjoint_coefficient q) hd (R.exteriorCartan q) hJ
      (R.exteriorCartan_exteriorAdjoint q) hb hbottom f hf hfw₀
  obtain ⟨F, hF, hirr, e, _, he⟩ := R.exists_hilbertModelOfFiniteDimensionalAction ρV hi dV hcV hdV
  let dF := harishChandraLieAction R F.toFrechet
  let pF := e.toLinearMap.comp p
  have hpF : Function.Surjective pF := e.surjective.comp hp
  have hpFLie (Y) (x : S.toSubmodule) : pF (dS Y x) = dF Y (pF x) := by
    change e (p (dS Y x)) = _
    rw [hpLie]
    exact he Y (p x)
  have hS (X : 𝔱) (x : ⋀[ℂ]^q R.complexLieAlgebra) (hx : x ∈ S.toSubmodule) :
      d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x ∈ S.toSubmodule :=
    (dS ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) ⟨x, hx⟩).2
  obtain ⟨hspan, himage⟩ := R.compactCartanWeightSpaces_of_subquotient b wt hb hS pF
    (e := dF) hpF (fun X x => hpFLie ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x)
  let fF := pF z
  have hfF : fF ≠ 0 := fun h => hpz (e.injective (h.trans e.map_zero.symm))
  have hfw : fF ∈ R.compactCartanWeightSpace dF η₀ := by
    apply (R.mem_compactCartanWeightSpace).mpr
    intro X
    rw [show fF = pF z from rfl, ← hpFLie, show
      dS ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) z = η₀ X • z from Subtype.ext (hw X), map_smul]
  refine ⟨F, hF, hirr, _, dF, isHarishChandraModuleOf_harishChandra R F.toFrechet,
    fF, hfF, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply top_unique
    rw [← hspan]
    exact iSup_le fun i => le_iSup (fun η => R.compactCartanWeightSpace dF η) (wt i)
  · intro η hη
    have hindex : ∃ i, wt i = η := by
      by_contra! hnone
      have hempty : b '' {i | wt i = η} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨i, hi, rfl⟩
        exact hnone i hi
      apply hη
      simp [himage η, hempty]
    obtain ⟨i, rfl⟩ := hindex
    exact hshift i
  · obtain ⟨j, hj, hj'⟩ := hbottom
    have hsingle : b '' {i | wt i = η₀} = {b j} := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact Set.mem_singleton_iff.mpr (congrArg (fun k => b k) (hj' i hi))
      · intro hx
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨j, hj, rfl⟩
    let : FiniteDimensional ℂ (harishChandraSpace R F.toFrechet) := e.finiteDimensional
    let : AddCommGroup S.toSubmodule := S.toSubmodule.addCommGroup
    let : Module ℂ S.toSubmodule := S.toSubmodule.module
    let : FiniteDimensional ℂ S.toSubmodule :=
      FiniteDimensional.finiteDimensional_submodule S.toSubmodule
    let B : Submodule ℂ (⋀[ℂ]^q R.complexLieAlgebra) := ℂ ∙ b j
    let T : Submodule ℂ S.toSubmodule := B.comap S.toSubmodule.subtype
    let : FiniteDimensional ℂ T := FiniteDimensional.finiteDimensional_submodule T
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hfw)
    rw [finrank_span_singleton hfF, himage η₀, hsingle]
    change Module.finrank ℂ (T.map pF) ≤ 1
    calc
      _ ≤ Module.finrank ℂ T := Submodule.finrank_map_le pF T
      _ = Module.finrank ℂ ↥(S.toSubmodule ⊓ B) := by
        rw [← Submodule.finrank_map_subtype_eq S.toSubmodule T]
        change Module.finrank ℂ (Submodule.map S.toSubmodule.subtype
          (B.comap S.toSubmodule.subtype)) = _
        rw [Submodule.map_comap_subtype]
      _ ≤ Module.finrank ℂ B := Submodule.finrank_mono inf_le_right
      _ = 1 := finrank_span_singleton (b.ne_zero j)
  · intro α hα Y hY
    change dF Y (pF z) = 0
    rw [← hpFLie, show dS Y z = 0 from Subtype.ext (hn α hα Y hY), map_zero]
  · let JF := e.toLinearMap.comp (JV.comp e.symm.toLinearMap)
    refine ⟨JF, ε, ⟨?_, ?_⟩, hε, ?_⟩
    · intro x
      change e (JV (e.symm (e (JV (e.symm x))))) = x
      rw [e.symm_apply_apply, hJV.1 (e.symm x), e.apply_symm_apply]
    · intro X x
      have he' : e.symm (dF X x) = dV X (e.symm x) := by
        apply e.injective
        rw [e.apply_symm_apply, he, e.apply_symm_apply]
      change e (JV (e.symm (dF X x))) = dF (R.complexLieCartan X) (e (JV (e.symm x)))
      rw [he', hJV.2, he]
    · change e (JV (e.symm (e (p z)))) = ε • e (p z)
      rw [e.symm_apply_apply]
      exact (congrArg e hJVz).trans (e.map_smul ε (p z))

/-- The finite-dimensional irreducible Hilbert factor has a one-dimensional
weight space of weight `-2ρ` spanned by a vector killed by the negative root
spaces. Its compact Cartan weight spaces span its Harish-Chandra module, with
every weight equal to `-2ρ` plus a sum of positive roots. -/
theorem exists_hilbertLowestWeightRepresentation_with_weights
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    ∃ F : HilbertRepresentation.{v, w} G, FiniteDimensional ℂ F.Space ∧ F.IsIrreducible ∧
      ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
        (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
        IsHarishChandraModuleOf R F.toFrechet ρ d ∧
        ∃ f : harishChandraSpace R F.toFrechet, f ≠ 0 ∧
          R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) d ∧
          R.compactCartanWeightSpace d (-(2 • rho Δ)) = ℂ ∙ f ∧
          ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0 := by
  obtain ⟨F, hF, hirr, ρ, d, hHC, f, hf, hweights, hline, hnegative, _⟩ :=
    R.exists_hilbertLowestWeightRepresentation_with_weights_and_involution h𝔱 hΔ
  exact ⟨F, hF, hirr, ρ, d, hHC, f, hf, hweights, hline, hnegative⟩

end Langlands.RealReductive.RealReductiveGroup

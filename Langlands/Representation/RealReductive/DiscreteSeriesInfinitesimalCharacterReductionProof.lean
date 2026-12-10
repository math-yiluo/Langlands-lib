import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionStatement
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.SplitComponentProductProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Infinitesimal character from slice unitarity -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- An irreducible Hilbert representation unitary on the norm-one group and scalar on the
split component is admissible on the maximal compact subgroup. -/
theorem isAdmissibleLC_of_isUnitaryOnZeroGroup (hR : R.IsInnerType)
    (π : HilbertRepresentation.{v, w} G) (hirr : π.IsIrreducible)
    (hunit : IsUnitaryOnZeroGroup R π) (χ : R.splitComponent →* ℂˣ)
    (hscalar : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ) • x) :
    IsAdmissibleLC π.toFrechet.action R.maximalCompact := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let project : G →* R.zeroGroup :=
    (MonoidHom.fst R.zeroGroup R.splitComponent).comp e.symm.toMulEquiv.toMonoidHom
  have project_zeroGroup (m : R.zeroGroup) : project (m : G) = m := by
    change (e.symm (m : G)).1 = m
    have hm : e (m, 1) = (m : G) := by simpa using he (m, 1)
    rw [← hm, e.symm_apply_apply]
  let π₀ : HilbertRepresentation.{v, w} G := {
    Space := π.Space
    action := π.action.comp (R.zeroGroup.subtype.comp project)
    continuous_action := π.continuous_action.comp
      ((continuous_subtype_val.comp e.symm.continuous.fst).prodMap continuous_id) }
  have hunit₀ : π₀.IsUnitary := fun g => hunit (project g)
  have hirr₀ : π₀.IsIrreducible := by
    refine ⟨hirr.1, fun W hclosed hstable => hirr.2 W hclosed ?_⟩
    intro g x hx
    obtain ⟨⟨m, a⟩, rfl⟩ := e.surjective g
    have hm := hstable (m : G) x hx
    change π.action (project (m : G) : G) x ∈ W at hm
    rw [project_zeroGroup] at hm
    rw [he, map_mul, mul_apply_eq_comp, hscalar, map_smul]
    exact W.smul_mem (χ a : ℂ) hm
  have hagree (k : R.maximalCompact) (x : π.Space) :
      π₀.action (k : G) x = π.action (k : G) x := by
    let m : R.zeroGroup := ⟨k, R.maximalCompact_le_zeroGroup k.property⟩
    change π.action (project (m : G) : G) x = π.action (m : G) x
    rw [project_zeroGroup]
  have hadm := R.isAdmissible_of_isIrreducible_isUnitary π₀ hirr₀ hunit₀
  intro d τ hτ
  let : FiniteDimensional ℂ (Archimedean.intertwiners π₀.action R.maximalCompact d τ) :=
    hadm d τ hτ
  apply Submodule.finiteDimensional_of_le
    (S₂ := Archimedean.intertwiners π₀.action R.maximalCompact d τ)
  intro T hT k x
  rw [hagree]
  exact hT k x

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- The infinitesimal-character clause follows from the irreducible admissible character
theorem. -/
theorem discreteSeriesInfinitesimalCharacterReduction :
    DiscreteSeriesInfinitesimalCharacterReductionStatement.{u, v, w} R := by
  intro hcharacters hR μ _ π ⟨hirr, hdiscrete, χ, _, hscalar⟩
  have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hR π hirr hdiscrete.1 χ hscalar
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  exact ⟨_, _, hHC, ((hcharacters 𝔸 G R π.toFrechet hirr hadm).2 _ _ hHC).1 hR⟩

end Langlands.RealReductive

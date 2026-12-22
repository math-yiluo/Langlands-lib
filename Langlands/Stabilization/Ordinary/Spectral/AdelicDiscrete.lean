import Langlands.Stabilization.Ordinary.Spectral.DiscreteCoverage
import Langlands.TraceFormula.Ordinary.DiscreteLinear

/-! The ordinary discrete distribution on adelic centrally projected tests. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

open DiscreteCoverage

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar
  Langlands.TraceFormula.Ordinary.componentFintype

variable (D : DiscreteSystem.{w} G)

/-- The finite direct sum of adelic central projections, in product coordinates. -/
abbrev Tests := ∀ i, (D.component i).A.project.range

/-- Use the same linear section of the central projection at every level. -/
def sectionMap (i : G.Index) :
    (D.component i).A.project.range →ₗ[ℂ] (D.component i).A.D.normOne :=
  ((D.component i).A.project.rangeRestrict.exists_rightInverse_of_surjective
    (D.component i).A.project.range_rangeRestrict).choose

theorem project_sectionMap (i : G.Index) (g : (D.component i).A.project.range) :
    (D.component i).A.project (sectionMap D i g) = g.val :=
  congrArg Subtype.val (DFunLike.congr_fun
    ((D.component i).A.project.rangeRestrict.exists_rightInverse_of_surjective
      (D.component i).A.project.range_rangeRestrict).choose_spec g)

/-- The central projection of the discrete trace in each component. -/
def value (t : ℝ) (g : Tests D) : ℂ :=
  ∑ i, (D.component i).projected t (sectionMap D i (g i))

/-- The trace character on a section of the projected test. -/
def character (π : DiscreteClass G) (g : Tests D) : ℂ :=
  π.2.character (D.component π.1).dg (sectionMap D π.1 (g π.1)).val

variable {D} (L : D.Level)

/-- Extend each component by the prescribed outside units. -/
def extend : L.Tests →ₗ[ℂ] Tests D := LinearMap.piMap fun i => (L.test i).adelic

@[simp] theorem value_extend (t : ℝ) (f : L.Tests) :
    value D t (extend L f) = discreteAt D L t f := rfl

@[simp] theorem character_extend (π : DiscreteClass G) (f : L.Tests) :
    character D π (extend L f) = L.value π f := rfl

/-- Every projected tuple occurs at every sufficiently large set of places. -/
theorem eventually_range (g : Tests D) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ M : D.Level, M.V = V ∧ Refines L M ∧
      g ∈ (extend M).range := by
  filter_upwards [eventually_discreteLevel L (fun i => sectionMap D i (g i))] with V hV
  obtain ⟨M, hM, h, f, hf⟩ := hV
  refine ⟨M, hM, h, f, funext fun i => Subtype.ext ?_⟩
  exact (hf i).symm.trans (project_sectionMap D i (g i))

/-- A common level for the two arguments of an additivity test. -/
theorem pair (g g' : Tests D) : ∃ M : D.Level, Refines L M ∧
    g ∈ (extend M).range ∧ g' ∈ (extend M).range := by
  obtain ⟨_, ⟨M, hM, rM, h⟩, N, hN, rN, f, rfl⟩ :=
    ((eventually_range L g).and (eventually_range L g')).exists
  have r : Refines N M :=
    ⟨(hN.trans hM.symm).le, rM.levels.trans rN.levels.symm, rM.torus.trans rN.torus.symm⟩
  exact ⟨M, rM, h, r.enlarge f, funext (r.adelic_enlarge f)⟩

variable {t : ℝ} (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)

/-- The linear form on the full projected adelic space. Estimates on one
cofinal family suffice. -/
def distribution (he : ∀ M, Refines L M → ∀ f, M.Estimated t f) : Tests D →ₗ[ℂ] ℂ where
  toFun := value D t
  map_add' g g' := by
    obtain ⟨M, h, ⟨f, rfl⟩, f', rfl⟩ := pair L g g'
    rw [← map_add]
    exact map_add (discreteAtLinear D M t (he M h)) f f'
  map_smul' c g := by
    obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L g).exists
    rw [← map_smul]
    exact map_smul (discreteAtLinear D M t (he M h)) c f

@[simp] theorem distribution_extend (M : D.Level) (f : M.Tests) :
    distribution L he (extend M f) = discreteAt D M t f := rfl

theorem eq_iff (u : Tests D →ₗ[ℂ] ℂ) :
    u = distribution L he ↔ ∀ M, Refines L M → ∀ f, u (extend M f) = discreteAt D M t f := by
  constructor
  · rintro rfl M _ f
    rfl
  · intro h
    apply LinearMap.ext
    intro g
    obtain ⟨_, M, _, r, f, rfl⟩ := (eventually_range L g).exists
    exact h M r f

/-- The expansion on the entire unitary fibre, including the terms with zero weight. -/
theorem expansion (g : Tests D) :
    HasSum (fun π : D.Fibre t => aDisc D ⟨π.1, π.2.val⟩ * character D ⟨π.1, π.2.val⟩ g)
      (distribution L he g) := by
  obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L g).exists
  exact discreteAt_expansion_all D M t f (he M h f)

end Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

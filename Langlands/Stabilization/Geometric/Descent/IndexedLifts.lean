import Langlands.Stabilization.Geometric.Descent.UnipotentLevelTest
import Langlands.Stabilization.Geometric.Descent.IndexedPairs
import Langlands.Stabilization.Geometric.Descent.RawInvariantRows

/-! # Orbital measures on the unipotent indices of a descendant -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent.UnipotentIndices

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)} {l : H.Index}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    {hb : UnipotentBoundedStatement.{u}} {hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S}

/-- Choices of quotient measures on the pure representatives and their actual
ratios to the orbital basis. -/
structure Ratios (D : DistributionBasis ζ S T) (l : H.Index) (hb : UnipotentBoundedStatement.{u})
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) where
  measure : ∀ b : ↥(UnipotentIndices H S l), OrbitalLift.QuotientMeasure (orbit b ζ hb hS).heightPoint
  ratio : ↥(UnipotentIndices H S l) → ℂˣ
  realizes : ∀ b, (orbit b ζ hb hS).HasOrbitalRatio D (measure b) (ratio b)

namespace Ratios

variable (M : Ratios D l hb hS)

def lifts : D.UnipotentLifts ↥(UnipotentIndices H S l) where
  rep b := orbit b ζ hb hS
  unip b := D.ΓunipAt_subset _ (orbital_mem b hb hS D)
  measure := M.measure
  ratio := M.ratio
  realizes := M.realizes

/-- The normalization only uses levels in the one component under consideration. -/
def normalize {K : Levels (H.component l).G} (hK : HyperspecialOutside S K)
    (hR : RationalUnipotentRatioStatement.{u}) (hζ : ζ.TrivialOnBoundedOutside S) :
    NormalizedRows M.lifts (H.indices S l) := by
  choose a hp hd ho hm hr using fun b =>
    (orbit b ζ hb hS).normalizedLift_exists hK hR hζ (orbital_mem b hb hS D) (M.realizes b)
  exact ⟨a, hp, hd, ho, hm, hr⟩

theorem normalized (b : ↥(UnipotentIndices H S l)) :
    (⟨l, rep b⟩ : Σ j, (H.component j).points) =
      ⟨(M.lifts.rep b).i, (M.lifts.rep b).s⁻¹ * (M.lifts.rep b).x⟩ := by
  change _ = (⟨l, 1⁻¹ * rep b⟩ : Σ j, (H.component j).points)
  rw [inv_one, one_mul]

variable (N : NormalizedRows M.lifts (H.indices S l))

theorem point (b : ↥(UnipotentIndices H S l)) :
    (N.lift b).point.val = H.rationalAt S l (rep b) := by
  have h := N.point b
  change _ = (⟨H.indices S l, H.rationalAt S l (1⁻¹ * rep b)⟩ : H.Points S) at h
  rw [inv_one, one_mul] at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem distinct : N.Distinct := by
  intro b m h
  rw [M.point N b, M.point N m] at h
  exact (eq_iff b m).mpr h

end Ratios

end Langlands.Stabilization.Geometric.Descent.UnipotentIndices

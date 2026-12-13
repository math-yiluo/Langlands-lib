import Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement

/-! # Descent of Cartan orbital integrals to a connected centralizer -/

noncomputable section

set_option autoImplicit false

open Filter Topology
open scoped ContDiff

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration RealReductiveGroup

universe u v

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

/-- The neutral component of the centralizer in the zero group. -/
abbrev cartanDescentGroup (s : R.zeroGroup) : Subgroup R.zeroGroup :=
  let C := Subgroup.centralizer ({s} : Set R.zeroGroup)
  (Subgroup.connectedComponentOfOne C).map C.subtype

/-- The subgroup of the connected centralizer fixing the Cartan pointwise. -/
abbrev cartanDescentSubgroup (s : R.zeroGroup) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    Subgroup (R.cartanDescentGroup s) :=
  (R.cartanSubgroup 𝔥).subgroupOf (R.cartanDescentGroup s)

variable (s : R.zeroGroup) (𝔥 : LieSubalgebra ℝ R.lieAlgebra)

scoped instance descentQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient (R.cartanDescentSubgroup s 𝔥)) := borel _

scoped instance descentQuotientBorelSpace :
    BorelSpace (LeftQuotient (R.cartanDescentSubgroup s 𝔥)) := ⟨rfl⟩

/-- A nonzero locally finite invariant measure, with no specified scale. -/
def IsCartanDescentMeasure (η : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥))) : Prop :=
  η ≠ 0 ∧ IsFiniteMeasureOnCompacts η ∧ ∀ l : R.cartanDescentGroup s,
    MeasurePreserving (rightTranslate (R.cartanDescentSubgroup s 𝔥) l) η η

/-- The Lie algebra orbital integral on the connected centralizer. -/
def cartanDescentIntegral (η : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥)))
    (Y : R.cartanZeroLieAlgebra 𝔥) (F : 𝔸 → ℂ) : ℂ :=
  ∫ q, F ((R.adjoint (((q.out : R.zeroGroup) : G)⁻¹)
    (R.cartanZeroToCartan 𝔥 Y : R.lieAlgebra)) : 𝔸) ∂η

end RealReductiveGroup

/-- Two Cartans through a common element admit the same descended test. -/
def CartanCentralizerDescentStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsConnectedRealPoints →
    ∀ 𝔥 𝔥' : LieSubalgebra ℝ R.lieAlgebra,
      R.IsThetaStableCartan 𝔥 → R.IsThetaStableCartan 𝔥' →
    ∀ s : R.zeroGroup, s ∈ R.cartanSubgroup 𝔥 → s ∈ R.cartanSubgroup 𝔥' →
    ∀ (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
      (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure]
      [IsMulRightInvariant μH] (ν : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
      (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure]
      [IsMulRightInvariant μH'] (ν' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
      IsCompatible (R.cartanSubgroup 𝔥) μ μH ν →
      IsCompatible (R.cartanSubgroup 𝔥') μ μH' ν' →
      ∃ (η : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥)))
        (η' : Measure (LeftQuotient (R.cartanDescentSubgroup s 𝔥'))),
        R.IsCartanDescentMeasure s 𝔥 η ∧ R.IsCartanDescentMeasure s 𝔥' η' ∧
        ∀ f : R.zeroGroup → ℂ, R.IsSmoothOnZeroGroup f → HasCompactSupport f →
        ∃ F : 𝔸 → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
          (∀ᶠ Y : R.cartanZeroLieAlgebra 𝔥 in 𝓝 0,
            R.IsRegular ((s * R.cartanZeroExp 𝔥 Y : R.zeroGroup) : G) →
            cartanOrbitalIntegral 𝔥 ν (s * R.cartanZeroExp 𝔥 Y) f =
              R.cartanDescentIntegral s 𝔥 η Y F) ∧
          (∀ᶠ Y : R.cartanZeroLieAlgebra 𝔥' in 𝓝 0,
            R.IsRegular ((s * R.cartanZeroExp 𝔥' Y : R.zeroGroup) : G) →
            cartanOrbitalIntegral 𝔥' ν' (s * R.cartanZeroExp 𝔥' Y) f =
              R.cartanDescentIntegral s 𝔥' η' Y F)

end Langlands.RealReductive

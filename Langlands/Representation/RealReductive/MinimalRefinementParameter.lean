import Langlands.Representation.RealReductive.MinimalRefinementLevi
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The parameter of a minimal refinement -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}

/-- The projection of the refined split part to the original split part. -/
def refinementSplitProjection (P S : ParabolicPair R) : S.splitPart →ₗ[ℝ] P.splitPart :=
  (P.splitProj.comp S.splitPart.subtype).codRestrict _ fun X => P.splitProj_mem X

/-- The complementary projection of the refined split part to the Levi split part. -/
def refinementLeviProjection (h : P.IsMinimalRefinement S) :
    S.splitPart →ₗ[ℝ] (zeroLeviRefinement h).splitPart :=
  (S.splitPart.subtype - P.splitProj.comp S.splitPart.subtype).codRestrict _ fun X => by
    change (X : 𝔸) - P.splitProj X ∈ S.splitPart ⊓ LinearMap.ker P.splitProj
    exact ⟨S.splitPart.sub_mem X.property (h.2.1 (P.splitProj_mem X)),
      LinearMap.mem_ker.mpr (by rw [map_sub, P.splitProj_of_mem (P.splitProj_mem X), sub_self])⟩

@[simp] theorem refinementSplitProjection_inclusion (h : P.IsMinimalRefinement S)
    (X : P.splitPart) : refinementSplitProjection P S ⟨X, h.2.1 X.property⟩ = X :=
  Subtype.ext (P.splitProj_of_mem X.property)

@[simp] theorem refinementLeviProjection_inclusion (h : P.IsMinimalRefinement S)
    (X : P.splitPart) : refinementLeviProjection h ⟨X, h.2.1 X.property⟩ = 0 := by
  apply Subtype.ext
  change (X : 𝔸) - P.splitProj X = 0
  rw [P.splitProj_of_mem X.property, sub_self]

@[simp] theorem refinementSplitProjection_levi (h : P.IsMinimalRefinement S)
    (X : (zeroLeviRefinement h).splitPart) : refinementSplitProjection P S ⟨X, X.property.1⟩ = 0 :=
  Subtype.ext (LinearMap.mem_ker.mp X.property.2)

@[simp] theorem refinementLeviProjection_levi (h : P.IsMinimalRefinement S)
    (X : (zeroLeviRefinement h).splitPart) : refinementLeviProjection h ⟨X, X.property.1⟩ = X := by
  apply Subtype.ext
  change (X : 𝔸) - P.splitProj X = X
  rw [LinearMap.mem_ker.mp X.property.2, sub_zero]

/-- Extend the inducing parameters by composing with the two split projections.
The shifts ensure that the normalized exponents add in induction in stages. -/
def refinementParameter (h : P.IsMinimalRefinement S) (η : (zeroLeviRefinement h).ComplexDual) :
    P.ComplexDual →ᴬ[ℂ] S.ComplexDual := by
  let T := zeroLeviRefinement h
  let L : P.ComplexDual →ₗ[ℂ] S.ComplexDual :=
    { toFun := fun ν => (show P.splitPart →ₗ[ℝ] ℂ from ν).comp (refinementSplitProjection P S)
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let shiftP : S.ComplexDual :=
    (ComplexDual.ofReal P P.rho : P.splitPart →ₗ[ℝ] ℂ).comp (refinementSplitProjection P S)
  let shiftT : S.ComplexDual :=
    ((η + ComplexDual.ofReal T T.rho : T.ComplexDual) : T.splitPart →ₗ[ℝ] ℂ).comp
      (refinementLeviProjection h)
  let shift := shiftP + shiftT - ComplexDual.ofReal S S.rho
  letI : FiniteDimensional ℂ P.ComplexDual := (ComplexDual.coordinates P).symm.finiteDimensional
  exact ⟨L.toAffineMap + AffineMap.const ℂ P.ComplexDual shift,
    L.continuous_of_finiteDimensional.add continuous_const⟩

theorem refinementParameter_add_rho (h : P.IsMinimalRefinement S)
    (η : (zeroLeviRefinement h).ComplexDual) (ν : P.ComplexDual) (H : S.splitPart) :
    refinementParameter h η ν H + (S.rho H : ℂ) =
      (ν (refinementSplitProjection P S H) + (P.rho (refinementSplitProjection P S H) : ℂ)) +
      (η (refinementLeviProjection h H) +
        ((zeroLeviRefinement h).rho (refinementLeviProjection h H) : ℂ)) := by
  change ν (refinementSplitProjection P S H) +
    ((P.rho (refinementSplitProjection P S H) : ℂ) +
      (η (refinementLeviProjection h H) +
        ((zeroLeviRefinement h).rho (refinementLeviProjection h H) : ℂ)) - (S.rho H : ℂ)) +
      (S.rho H : ℂ) = _
  abel

theorem refinementParameter_add_rho_inclusion (h : P.IsMinimalRefinement S)
    (η : (zeroLeviRefinement h).ComplexDual) (ν : P.ComplexDual) (X : P.splitPart) :
    refinementParameter h η ν ⟨X, h.2.1 X.property⟩ + (S.rho ⟨X, h.2.1 X.property⟩ : ℂ) =
      ν X + (P.rho X : ℂ) := by
  rw [refinementParameter_add_rho, refinementSplitProjection_inclusion h, refinementLeviProjection_inclusion h]
  simp

theorem refinementParameter_add_rho_levi (h : P.IsMinimalRefinement S)
    (η : (zeroLeviRefinement h).ComplexDual) (ν : P.ComplexDual) (X : (zeroLeviRefinement h).splitPart) :
    refinementParameter h η ν ⟨X, X.property.1⟩ + (S.rho ⟨X, X.property.1⟩ : ℂ) =
      η X + ((zeroLeviRefinement h).rho X : ℂ) := by
  rw [refinementParameter_add_rho, refinementSplitProjection_levi h, refinementLeviProjection_levi h]
  simp

end Langlands.RealReductive.ParabolicPair

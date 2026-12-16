import Langlands.Representation.RealReductive.VoganCuspidalCharacter
import Langlands.Representation.RealReductive.VoganGeometryTrace

/-! # The differential on the cuspidal inducing line -/

noncomputable section
namespace Langlands.RealReductive.VoganCharacterData.CuspidalPresentation
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {γ : VoganCharacterData R} {P : ParabolicPair R}
  (D : CuspidalPresentation.{u,v,w} γ P)

local notation "T" => P.realSplitInduction.pullLie D.borel.standardMap

/-- The Cartan part of an element of the theta-stable parabolic in the zero Levi. -/
def cartanProjection : D.borel.lie →ₗ[ℂ] D.cartan.complexLie :=
  (D.borel.levi.complexInclusion.toLinearMap.comp D.borel.projection.toLinearMap).codRestrict
    D.cartan.complexLie (fun X => by rw [← D.range_eq]; exact ⟨D.borel.projection X,rfl⟩)

theorem cartanProjection_eq (X : D.borel.lie) :
    D.borel.levi.complexInclusion (D.borel.projection X) =
      (D.cartanProjection X : P.zeroLevi.complexLieAlgebra) := rfl

theorem cartanProjection_nil (X : D.borel.nilradical) : D.cartanProjection X.val = 0 := by
  apply Subtype.ext
  change D.borel.levi.complexInclusion (D.borel.projection X.val) = 0
  rw [show D.borel.projection X.val = 0 from X.prop, map_zero]

/-- The weight on the compact Cartan after the determinant twist. -/
def compactInputWeight : Module.Dual ℂ D.cartan.complexLie :=
  γ.weight.comp D.inclusion + D.cartan.rhoParabolic (γ.weight.comp D.inclusion)

theorem standardInput_lie (X : D.borel.lie) (x : D.line.Space) :
    (D.borel.standardInput D.line).lieAction X x = D.compactInputWeight (D.cartanProjection X) • x := by
  apply D.coord.injective
  change D.coord (D.line.lieAction (D.borel.projection X) x + D.borel.nilModule.detDifferential X • x) = _
  rw [map_add, map_smul, map_smul, D.differential _ _ (D.cartanProjection_eq X),
    D.geometry.trace_projection X _ (D.cartanProjection_eq X), compactInputWeight,
    LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul, smul_eq_mul]
  ring

variable (ν : P.ComplexDual)

/-- The weight of the cuspidal inducing line on the pullback Lie algebra. -/
def inputWeight : Module.Dual ℂ (T) :=
  (D.compactInputWeight.comp D.cartanProjection).comp
      (P.realSplitInduction.pullProj D.borel.standardMap).lieHom.toLinearMap +
    (P.normalizedShift ν).comp (P.realSplitInduction.pullMap D.borel.standardMap).lieHom.toLinearMap

theorem inputWeight_apply (X : T) : D.inputWeight ν X =
    D.compactInputWeight (D.cartanProjection X.val.1) + P.normalizedShift ν X.val.2 := rfl

theorem cuspidalInput_lie (X : T) (x : (P.cuspidalInput ν D.borel D.line).Space) :
    (P.cuspidalInput ν D.borel D.line).lieAction X x = D.inputWeight ν X • x := by
  change D.line.Space at x
  have h := D.standardInput_lie X.val.1 x
  change D.line.lieAction (D.borel.projection X.val.1) x +
    D.borel.nilModule.detDifferential X.val.1 • x = _ at h
  change D.line.lieAction (D.borel.projection X.val.1) x +
    D.borel.nilModule.detDifferential X.val.1 • x + P.normalizedShift ν X.val.2 • x =
      D.inputWeight ν X • x
  rw [h,D.inputWeight_apply,add_smul]

theorem inputEquiv_lie (X : T) (x : (P.cuspidalInput ν D.borel D.line).Space) :
    D.inputEquiv ν ((P.cuspidalInput ν D.borel D.line).lieAction X x) =
      D.inputWeight ν X * D.inputEquiv ν x := by
  rw [D.cuspidalInput_lie, map_smul, smul_eq_mul]

theorem inputWeight_section (X : D.borel.lie) :
    D.inputWeight ν (P.realSplitInduction.pullSectionLie D.borel.standardMap X) =
      D.compactInputWeight (D.cartanProjection X) := by
  change D.compactInputWeight (D.cartanProjection X) +
    P.normalizedShift ν (P.complexParabolicZeroLeviInclusion (D.borel.standardMap.lieHom X)) = _
  rw [P.normalizedShift_inclusion,add_zero]

theorem inputWeight_nil (X : D.borel.nilradical) :
    D.inputWeight ν (P.realSplitInduction.pullSectionLie D.borel.standardMap X.val) = 0 := by
  rw [D.inputWeight_section,D.cartanProjection_nil,map_zero]

theorem inputWeight_kernel (X : P.zeroProjectionLie.ker) :
    D.inputWeight ν (P.realSplitInduction.pullIncl D.borel.standardMap X) = P.normalizedShift ν X.val := by
  change D.compactInputWeight (D.cartanProjection 0) + P.normalizedShift ν X.val = _
  rw [map_zero,map_zero,zero_add]

theorem inputWeight_split (H : P.splitPart) :
    D.inputWeight ν (P.realSplitInduction.pullIncl D.borel.standardMap
      ⟨P.realParabolicSplitVector H,LieHom.mem_ker.mpr (P.zeroProjectionLie_split H)⟩) =
      ν H + (P.rho H : ℂ) := by
  rw [D.inputWeight_kernel]
  exact P.normalizedShift_split ν H

theorem inputWeight_realNil (Y : R.lieAlgebra) (hy : (Y : 𝔸) ∈ P.nilradical) :
    D.inputWeight ν (P.realSplitInduction.pullIncl D.borel.standardMap
      ⟨P.realParabolicNilVector Y hy,LieHom.mem_ker.mpr (P.zeroProjectionLie_nil Y hy)⟩) = 0 := by
  rw [D.inputWeight_kernel]
  exact P.normalizedShift_nil ν Y hy

end Langlands.RealReductive.VoganCharacterData.CuspidalPresentation

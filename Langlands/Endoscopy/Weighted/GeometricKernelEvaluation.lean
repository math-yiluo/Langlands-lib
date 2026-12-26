import Langlands.Endoscopy.Weighted.GeometricComplexEvaluation
import Langlands.Endoscopy.Weighted.CocharacterKernelDuality

/-! # The local Tate comparison for a geometric morphism killed by the differential -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricIntegralForms
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Principal LocalDuality CocharacterComplex LatticeExponential groupCohomology
open ClassFieldTheory.Local GaloisCohomology.Local TorusLogCup Tate _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {F K W N : Type} [Field F] [Field K] [Algebra F K] [Group W]
  [CommGroup N] [MulDistribMulAction W N]
  {S T U : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S ⟶ T} {d : T ⟶ U} {π : W →* (K ≃ₐ[F] K)}

/-- Apply the map into the kernel on geometric points. -/
def kernelPoints (K : Type) [Field K] [Algebra F K] (h : i ≫ d = 0) :
    KernelTorusMap (Points F K S) (points K d) where
  incl := push F K i
  equivariant := push_action i
  killed x := by
    change push F K d (push F K i x) = 1
    rw [push_comp, h]
    exact comp_groupHom_zero x
  regular _ hz := hz.comp _

/-- Apply the same map on geometric cocharacters. -/
def kernelLattice (π : W →* (K ≃ₐ[F] K)) (h : i ≫ d = 0) :
    (lattices π d).KernelMap π S where
  f := post F K i
  equivariant w x := (cocharacterLattice.galoisRepresentation_postcompose F K i (π w) x).symm
  killed x := by
    change post F K d (post F K i x) = 0
    rw [post_comp, h]
    change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (0 : S ⟶ U) = 0
    rw [Functor.map_zero, comp_zero]

variable {E : Type} [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
  (c : Coefficients π N) (hT : IsSplitTorus (baseChanged F K T).toGrp)
  (hU : IsSplitTorus (baseChanged F K U).toGrp) (h : i ≫ d = 0)

/-- Restrict the coefficient homomorphism along the splitting field inclusion. -/
def Coefficients.finite (E : Type) [Field E] [Algebra F E] [Algebra E K] :
    unitsRepresentation F E →+ Additive N :=
  (c.val.comp (Units.map (algebraMap E K).toMonoidHom)).toAdditive

theorem kernel_power (a : Forms (Lattice F K T) ℤ) (v : Additive Eˣ) (x : Lattice F E S) :
    (evaluation d c hT hU).left a ((kernelPoints K h).incl
      (tensorPoints F E K S (v ⊗ₜ[IntegralScalar.{0}] x)).toMul) =
    (c.finite E v).toMul ^ a.toAdd ((kernelLattice π h).f
      (cocharacterLattice.towerExtension F E K S x)) := by
  change c.val (evaluate F K T hT a (push F K i (GaloisPoint.relativeExtend F E K S.toGrp
    (point F E S v.toMul x)))) = _
  rw [extend_point, push_point, evaluate_point, map_zpow]
  rfl

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  [FiniteDimensional F E] [IsGalois F E] [TopologicalSpace W]
  [Module.Free ℤ (Lattice F K T)] [Module.Free ℤ (Lattice F K U)]
  (reg : (W → Dual (Lattice F K U)) → Prop)
  (hE : IsSplitTorus (baseChanged F E S).toGrp)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom E).comp π))
  {phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ}
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom E).comp π) (c.finite E)
    (finiteInvariant F E K) phase)

include I in
/-- The kernel restriction of the logarithmic pairing agrees with the local Tate
    pairing when the phase is normalized on inflated splitting field cocycles. -/
theorem kernel_natural (hS : IsTorus S.toGrp) :
    TorusComplex.Natural (kernelPoints K h).classMap
      (TorusComplex.projection (B' := geometricDual F K S) ((lattices π d).dual reg)
        (KernelMap.action π S) (dualMap (post F K i))
        ((kernelLattice π h).eqv reg) ((kernelLattice π h).trivial_d reg))
      (tateClassPairing F K S hS (KernelMap.action π S) (KernelMap.fixed hE onto))
      (Evaluation.pairing phase (evaluation d c hT hU) reg) :=
  (kernelLattice π h).natural reg hE onto (evaluation d c hT hU) (kernelPoints K h)
    (c.finite E) I (kernel_power c hT hU h) hS

end Langlands.Endoscopy.Weighted.GeometricIntegralForms

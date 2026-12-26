import Langlands.Endoscopy.Weighted.GeometricKernelEvaluation
import Langlands.Endoscopy.Weighted.IteratedComparison
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Logarithmic pairing over an algebraic closure and change of coordinates -/

noncomputable section
namespace Langlands.Endoscopy

namespace Principal.TorusComplex.Pairing
variable {Γ W A B U V X Y : Type*} [Group Γ] [Group W]
  [CommGroup A] [CommGroup B] [CommGroup U] [CommGroup V] [CommGroup X] [CommGroup Y]
  {C : TorusComplex Γ U V} {D : TorusComplex W X Y} (P : C.Pairing D)

/-- Change the geometric coordinates of a pairing by a map of complexes. -/
def alongLeft {C₀ : TorusComplex Γ A B} (p : C₀.Map C) : C₀.Pairing D where
  pair x y := P.pair (p.push x) y
  mul_left x z y hx hz h hy := by
    have h' := p.cycle h
    rw [p.push_mul] at h' ⊢
    exact P.mul_left _ _ _ (p.cycle hx) (p.cycle hz) h' hy
  mul_right _ _ _ hx hy hz h := P.mul_right _ _ _ (p.cycle hx) hy hz h
  change_left x y u hx hy h := by
    have h' := p.cycle h
    rw [p.push_mul, p.boundary] at h' ⊢
    exact P.change_left _ _ _ (p.cycle hx) hy h'
  change_right _ _ _ hx hy h := P.change_right _ _ _ (p.cycle hx) hy h

/-- Change the dual coordinates of a pairing by a map of complexes. -/
def alongRight {D₀ : TorusComplex W A B} (q : D₀.Map D) : C.Pairing D₀ where
  pair x y := P.pair x (q.push y)
  mul_left _ _ _ hx hz h hy := P.mul_left _ _ _ hx hz h (q.cycle hy)
  mul_right x y z hx hy hz h := by
    have h' := q.cycle h
    rw [q.push_mul] at h' ⊢
    exact P.mul_right _ _ _ hx (q.cycle hy) (q.cycle hz) h'
  change_left _ _ _ hx hy h := P.change_left _ _ _ hx (q.cycle hy) h
  change_right x y u hx hy h := by
    have h' := q.cycle h
    rw [q.push_mul, q.boundary] at h' ⊢
    exact P.change_right _ _ _ hx (q.cycle hy) h'

end Principal.TorusComplex.Pairing

namespace Weighted.GeometricIntegralForms
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open Principal LocalDuality CocharacterComplex LatticeExponential groupCohomology
open ClassFieldTheory.Local GaloisCohomology.Local TorusLogCup Tate _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {F K W N : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosure F K]
  [Group W] [CommGroup N] [MulDistribMulAction W N]
  {S T U T' U' : CommGroupScheme (Spec (CommRingCat.of F))}
  {π : W →* (K ≃ₐ[F] K)} (c : Coefficients π N)
  (phase : H2 (Rep.ofMulDistribMulAction W N) →+ Additive ℂˣ)
  (d : T ⟶ U) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

theorem splitOver (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K] (hT : IsTorus T.toGrp) :
    IsSplitTorus (baseChanged F K T).toGrp := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  exact (hT.baseChange (K := K)).isRelativeTorus.isSplitTorus_of_isAlgClosed

/-- The logarithmic pairing for any morphism of tori with fixed coefficient map and phase. -/
def pairing (reg : (W → Dual (Lattice F K U)) → Prop) :
    (points K d).Pairing ((lattices π d).dual reg) := by
  let : Module.Free ℤ (Lattice F K T) := (splitOver K hT).free_finite_cocharacterLattice.1
  let : Module.Free ℤ (Lattice F K U) := (splitOver K hU).free_finite_cocharacterLattice.1
  exact Evaluation.pairing phase (evaluation d c (splitOver K hT) (splitOver K hU)) reg

variable {d} {d' : T' ⟶ U'} {a : T ⟶ T'} {b : U ⟶ U'}
  (sq : d ≫ b = a ≫ d') (hT' : IsTorus T'.toGrp) (hU' : IsTorus U'.toGrp)
  {reg : (W → Dual (Lattice F K U)) → Prop} {reg' : (W → Dual (Lattice F K U')) → Prop}

theorem pairing_natural (hr : ∀ z, reg' z → reg (dualMap (post F K b) ∘ z)) :
    TorusComplex.Natural (pointMap K sq) ((latticeMap π sq).dual (reg := reg) (reg' := reg') hr)
      (pairing c phase d hT hU reg) (pairing c phase d' hT' hU' reg') := by
  let : Module.Free ℤ (Lattice F K T) := (splitOver K hT).free_finite_cocharacterLattice.1
  let : Module.Free ℤ (Lattice F K U) := (splitOver K hU).free_finite_cocharacterLattice.1
  let : Module.Free ℤ (Lattice F K T') := (splitOver K hT').free_finite_cocharacterLattice.1
  let : Module.Free ℤ (Lattice F K U') := (splitOver K hU').free_finite_cocharacterLattice.1
  exact natural c (splitOver K hT) (splitOver K hU) sq (splitOver K hT') (splitOver K hU') phase hr

omit [IsAlgClosure F K] in
theorem dual_zero (b : Dual (Lattice F K U)) : dualMap (post F K (0 : T ⟶ U)) b = 1 := by
  apply MonoidHom.ext
  intro x
  change b (Multiplicative.ofAdd (x.toAdd ≫
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map (0 : T ⟶ U))) = 1
  rw [Functor.map_zero, comp_zero]
  exact map_one b

variable {E : Type} [Field E] [Algebra F E] [Algebra E K] [IsScalarTower F E K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  [FiniteDimensional F E] [IsGalois F E] [TopologicalSpace W]
  {j : S ⟶ T} (hj : j ≫ d = 0) (reg : (W → Dual (Lattice F K U)) → Prop)
  (hE : IsSplitTorus (baseChanged F E S).toGrp)
  (onto : Function.Surjective ((AlgEquiv.restrictNormalHom E).comp π))
  (I : InflationInvariant ((AlgEquiv.restrictNormalHom E).comp π) (c.finite E)
    (finiteInvariant F E K) phase)

include I in
theorem pairing_kernel (hS : IsTorus S.toGrp) :
    TorusComplex.Natural (kernelPoints K hj).classMap
      (TorusComplex.projection (B' := geometricDual F K S) ((lattices π d).dual reg)
        (KernelMap.action π S) (dualMap (post F K j))
        ((kernelLattice π hj).eqv reg) ((kernelLattice π hj).trivial_d reg))
      (tateClassPairing F K S hS (KernelMap.action π S) (KernelMap.fixed hE onto))
      (pairing c phase d hT hU reg) := by
  let : Module.Free ℤ (Lattice F K T) := (splitOver K hT).free_finite_cocharacterLattice.1
  let : Module.Free ℤ (Lattice F K U) := (splitOver K hU).free_finite_cocharacterLattice.1
  exact kernel_natural c (splitOver K hT) (splitOver K hU) hj reg hE onto I hS

end Weighted.GeometricIntegralForms
end Langlands.Endoscopy

import Langlands.Endoscopy.Weighted.CentralProjection.ModelComparison
import Langlands.Endoscopy.Weighted.CentralProjection.LieComparisonProof
import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedHaarProof
import Langlands.Endoscopy.Weighted.CentralProjection.ModelLatticeTopologyProof

/-! # Proof of the comparison on integral Lie kernels -/

noncomputable section

open CategoryTheory AlgebraicGeometry ValuativeRel MulAction
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CentralProjection

open GroupScheme Nonstandard Module

universe i v u

private theorem eval_add {R : CommRingCat.{u}} {F S E : Type u} [Field F] [CommRing S]
    [Field E] [Algebra R F] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (f : F →ₐ[R] E) {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
    (z y : Additive (lieKernel G F)) :
    cotangentEval S f (z + y) = cotangentEval S f z + cotangentEval S f y := by
  unfold cotangentEval LinearMap.liftBaseChange
  rw [map_add, LinearMap.comp_add, map_add]

section

variable {R : CommRingCat.{u}} {F S E : Type u} [Field F] [CommRing S]
    [Field E] [Algebra R F] [Algebra R S] [Algebra R E] [Algebra S E] [IsScalarTower R S E]
    (f : F →ₐ[R] E) {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]
    {X : Type v} [AddCommGroup X] {I : Type i}
    (c : CotangentGenerators G S X I) (y : Additive (lieKernel G F))

private theorem eval_change :
    cotangentEval S (AlgHom.id R E) (lieKernelMapLinear G f y) = cotangentEval S f y := by
  unfold cotangentEval LinearMap.liftBaseChange
  apply congrArg (LinearMap.liftBaseChangeEquiv S)
  exact Lie.kernelFunctional_naturality G f y

private theorem toral_change :
    c.toral (AlgHom.id R E) (lieKernelMapLinear G f y) = c.toral f y := by
  unfold CotangentGenerators.toral
  rw [eval_change]

private theorem root_change :
    c.rootCoord (AlgHom.id R E) (lieKernelMapLinear G f y) = c.rootCoord f y := by
  funext i
  unfold CotangentGenerators.rootCoord
  rw [eval_change]

private theorem coords_rational {H : GroupScheme (Spec R)} [IsAffineHom H.X.hom]
    {D : BasedDatum.{i,v,v}} {c : CotangentGenerators G S D.X D.I}
    {b : CotangentGenerators H S (Dual ℤ (corootLattice D)) D.I} {q : H ⟶ G}
    (h : CoverCoordinates D (AlgHom.id R E) c b q) : CoverCoordinates D f c b q := by
  intro x
  have hx := h (lieKernelMapLinear H f x)
  rw [lieKernelHomLinear_map, toral_change, toral_change, root_change, root_change] at hx
  exact hx

end

set_option maxHeartbeats 1800000 in
theorem modelComparison : ModelComparisonStatement.{i,v,u} := by
  intro E _ _ K D roots x N hu
  let y := N.B.model.extend.symm N.B.model.x
  have hp : N.C.model.extend.symm N.C.model.x = N.z + Lie.targetMapLinear N.q K.F y := by
    apply N.C.model.extend.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    exact N.geometry.projection.base.symm.trans
      ((congrArg (fun t => N.geometry.projection.geom t.val)
        (N.B.model.extend.apply_symm_apply N.B.model.x)).symm.trans
        (N.geometry.projection.rational y))
  let z := lieKernelMapLinear N.G K.f N.z
  let w := Lie.targetMapLinear N.q E N.geometricPoint
  let g : Lie.AffinePoints N.G E := N.conjugator ≫ N.q.hom.hom
  have hgeom : geometricConjugate K.f g (N.C.model.extend.symm N.C.model.x) = z + w := by
    rw [hp]
    unfold geometricConjugate
    rw [map_add, map_add, ← lieKernelHomLinear_map, ← lieKernelHomLinear_adjoint]
    exact congrArg (· + w) (N.centralOverE g)
  have hz : CenterCoordinates D (AlgHom.id K.R E) N.c z N.a := by
    unfold CenterCoordinates z
    rw [toral_change, root_change]
    exact N.center
  have hs : Splits (centralPull D) x N.a N.component := by
    intro χ
    rw [← DFunLike.congr_fun N.torus χ, hgeom, ← hz.1 χ, ProjectionNode.component,
      ← (N.coords N.geometricPoint).1 χ]
    change cotangentEval K.S (AlgHom.id K.R E) (z + w) (N.c.torus χ) =
      cotangentEval K.S (AlgHom.id K.R E) z (N.c.torus χ) +
        cotangentEval K.S (AlgHom.id K.R E) w (N.c.torus χ)
    rw [eval_add, LinearMap.add_apply]
  have hr : N.toralCover := by
    unfold ProjectionNode.toralCover
    rw [← (N.coords N.geometricPoint).2]
    have h := N.toral
    rw [hgeom] at h
    funext α
    have hα := congrFun h α
    change cotangentEval K.S (AlgHom.id K.R E) (z + w) (N.c.root α) = 0 at hα
    rw [eval_add, LinearMap.add_apply, show cotangentEval K.S (AlgHom.id K.R E) z (N.c.root α) = 0
      from congrFun hz.2 α, zero_add] at hα
    exact hα
  obtain ⟨ha, hd, hz, _, hunit⟩ := hu K.f K.comap K.split N.G N.H N.q D (AddEquiv.refl _)
    N.c N.b (coords_rational K.f N.coords) N.z N.a N.component hs N.center
  refine ⟨hs, ha, hd, hr, hz, hunit, ?_⟩
  obtain ⟨hc, ho⟩ := modelLatticeTopology (F := K.F) K.integers N.G
  refine lieComparison N.C N.B N.j N.z (Lie.targetMapLieHom N.q K.F)
    N.geometry N.closed ?_ N.p₀ _ _ ho hc hunit
  intro s r t he hj
  exact normalizedHaar N.j _ _ t.val _ _ hj (N.normalization s r t he hj)

end Langlands.Endoscopy.Weighted.CentralProjection

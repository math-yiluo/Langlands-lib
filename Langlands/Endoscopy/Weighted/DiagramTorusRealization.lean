import Langlands.Endoscopy.Weighted.DiagramTorusMatch
import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.Endoscopy.Weighted.ToralConjugationProof

/-! # Realization of the source parameter by conjugate tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard LocalDuality GeometricLie

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {M : DiagramPinned F K}
  {e : M.datum.X ≃+ characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)}

/-- An embedding of the source torus with geometric conjugation to the
pinned torus inducing the specified character coordinates. -/
structure DiagramTorusRealization (M : DiagramPinned F K)
    (e : M.datum.X ≃+ characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S)) where
  j : S.toGrp ⟶ M.group
  mono : Mono j.hom.hom
  a : Points K M.group
  c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
    (CommGroupScheme.baseChange (algebraBaseMap F K)).obj M.pin.torus
  conjugates : ConjugatesTori K j M.pin.inclusion a c
  pullback : ∀ ξ : M.datum.X, e ξ = c.hom ≫ ξ

namespace DiagramTorusRealization
variable (r : DiagramTorusRealization M e) [IsAffineHom S.toGrp.X.hom]

private theorem comp_apply {U V W : GroupScheme (Spec (CommRingCat.of K))}
    (j : U ⟶ V) (f : V ⟶ W) (x : lieKernel U K) :
    Lie.targetMap (j ≫ f) K x = Lie.targetMap f K (Lie.targetMap j K x) :=
  Subtype.ext (Category.assoc x.val j.hom.hom f.hom.hom).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport the tangent vector to the pinned torus and evaluate all
characters there. -/
theorem mem (X : Additive (lieKernel S.toGrp F)) (z : ToralPoint M.datum K)
    (hz : ∀ ξ, torusDifferential K S (e ξ) X = z ξ) :
    Lie.targetMapLinear r.j F X ∈ stableToralClass M.pin z := by
  let t := Lie.kernelFieldExtension (K := K) S.toGrp X.toMul
  refine ⟨Lie.targetMap (CommGroupScheme.groupHom r.c.hom) K t, ?_, r.a, ?_⟩
  · intro ξ
    rw [← hz ξ, r.pullback, torusDifferential, Lie.characterValue_comp]
    rfl
  · apply Additive.toMul.injective
    apply (Lie.kernelBaseChangeEquiv F K M.group K).symm.injective
    rw [toMul_ofMul, MulEquiv.symm_apply_apply]
    refine (kernelBaseChangeEquiv_symm_adjoint_extend M.group r.a
      (Lie.targetMapLinear r.j F X)).trans ?_
    have h := r.conjugates
    unfold ConjugatesTori at h
    dsimp only at h
    change Lie.targetMap _ K (Lie.kernelFieldExtension (K := K) M.group
      (Lie.targetMap r.j F X.toMul)) = _
    rw [Lie.kernelFieldExtension_target, ← comp_apply, ← h, comp_apply]
    rfl

end DiagramTorusRealization

section Match
variable {L : Type} [NormedField L] [Algebra F L]
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero L] [IsUltrametricDist L] [CompleteSpace L] [FiniteDimensional F L]
  {m a h b g : DiagramPinned F L} (d : DiagramLieData m a h b g)
  {R : DiagramRootChart d.C L S} (u : DiagramTorusMatch R) (r : DiagramTorusRealization m R.coord)

/-- The parameter from the shifted exponential for any realization of
the remaining central coordinate. -/
theorem DiagramLieData.parameter_of_match (Z : g.lie) (hZ : IsDiagramCentralLie g.pin (u.v u.y).2 Z) :
    d.IsParameter (Lie.targetMapLinear r.j F u.X)
      (stableToralClass h.pin (diagramToralPoint h.datum L u.barred), Z) := by
  exact ⟨u.u, u.v, u.splitting, u.x, u.y, u.regular_points.1,
    r.mem u.X (d.sourcePoint u.x u.y) u.coord, rfl, hZ⟩

end Match
end Langlands.Endoscopy.Weighted

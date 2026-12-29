import Langlands.Endoscopy.Weighted.FacetOriginTorusMatrices
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-! # Specializing a common diagonal matrix to the two chart tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Prescribe all characters after mapping the units to a field. -/
private theorem exists_torus_specialization {L : Type*} [Field L]
    {T : CommGroupScheme (Spec (CommRingCat.of L))} (hT : IsSplitTorus T.toGrp)
    {X : Type*} [AddCommGroup X] (W : X ≃+ characterLattice T)
    {A : Type*} [CommRing A] (φ : X →+ Additive Aˣ) (σ : A →+* L) :
    ∃ s : Lie.AffinePoints T.toGrp L, ∀ χ : characterLattice T,
      (Lie.characterValue χ s : L) = σ ((φ (W.symm χ)).toMul : A) := by
  let ψ := (Units.map σ.toMonoidHom).toAdditive.comp (φ.comp W.symm.toAddMonoidHom)
  obtain ⟨s, hs⟩ := exists_torus_characterValue_eq hT ψ
  refine ⟨s, fun χ => ?_⟩
  rw [hs]
  rfl

/-- Both pinned torus representations specialize the same diagonal matrix. -/
theorem originTorusMatrices : OriginTorusMatricesStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C S T f h0 hadd
  let φ : D.X →+ Additive (sepClosureIntegers F)ˣ :=
    { toFun := fun χ => Additive.ofMul
        ⟨f χ, f (-χ), by rw [← hadd, add_neg_cancel, h0], by rw [← hadd, neg_add_cancel, h0]⟩
      map_zero' := by
        apply Additive.toMul.injective
        apply Units.ext
        exact h0
      map_add' := fun χ ψ => by
        apply Additive.toMul.injective
        apply Units.ext
        exact hadd χ ψ }
  let inc := algebraMap (sepClosureIntegers F) (SeparableClosure F)
  obtain ⟨h, hh⟩ := exists_torus_specialization C.p.isSplitTorus C.L.weight.toAddEquiv φ inc
  obtain ⟨h', hh'⟩ := exists_torus_specialization S.p.isSplitTorus S.L.weight.toAddEquiv φ
    B.integerResidue
  let g := GeneralLinear.diagonalMatrixUnits (sepClosureIntegers F)
    (fun a => (φ (T.weight a)).toMul)
  have hg : g.val = Matrix.diagonal (fun a => f (T.weight a)) := rfl
  refine ⟨g, h, h', ?_, ?_, ?_, ?_⟩
  · intro χ
    refine (hh (C.L.weight χ)).trans ?_
    exact congrArg (fun ψ => inc (f ψ)) (C.L.weight.toAddEquiv.symm_apply_apply χ)
  · intro χ
    refine (hh' (S.L.weight χ)).trans ?_
    exact congrArg (fun ψ => B.integerResidue (f ψ)) (S.L.weight.toAddEquiv.symm_apply_apply χ)
  · apply Units.ext
    rw [modelMatrix_torus]
    change _ = g.val.map inc
    rw [hg, Matrix.diagonal_map (map_zero _)]
    exact congrArg Matrix.diagonal (funext fun a => hh (T.common.left.wt a))
  · apply Units.ext
    rw [modelMatrix_torus]
    change _ = g.val.map B.integerResidue
    rw [hg, Matrix.diagonal_map (map_zero _)]
    apply congrArg Matrix.diagonal
    funext a
    refine (hh' (T.common.right.wt a)).trans ?_
    exact congrArg (fun χ => B.integerResidue (f χ)) (T.common.wt_eq a)

end Langlands.Endoscopy.Weighted.Facet

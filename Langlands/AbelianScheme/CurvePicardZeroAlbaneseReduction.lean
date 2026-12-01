import Langlands.AbelianScheme.CurvePicardZeroAlbaneseStatement
import Langlands.AbelianScheme.CurveJacobianFactorizationStatement
import Langlands.AbelianScheme.CurveJacobianHomExtProof
import Langlands.AbelianScheme.CurveJacobianPicardIdentityComponent

/-! # The Albanese variety of a curve is `Pic⁰`, granted the factorization through the Jacobian -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- **Albanese pairs are unique up to isomorphism.** If `(J, F)` and `(J', F')` both have the
Albanese property for `c : C ⟶ S`, then `J` and `J'` are isomorphic abelian schemes. -/
theorem IsAlbanese.nonempty_iso {S C : Scheme.{u}} {c : C ⟶ S} {J J' : AbelianScheme S}
    {F : pullback c c ⟶ J.X.left} {F' : pullback c c ⟶ J'.X.left}
    (hJ : IsAlbanese c J F) (hJ' : IsAlbanese c J' F') : Nonempty (J ≅ J') := by
  obtain ⟨f, hf, -⟩ := hJ.2.2 J' F' hJ'.1 hJ'.2.1
  obtain ⟨g, hg, -⟩ := hJ'.2.2 J F hJ.1 hJ.2.1
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine (hJ.2.2 J F hJ.1 hJ.2.1).unique ?_ (Category.comp_id F)
    change F ≫ hom f ≫ hom g = F
    rw [← Category.assoc, hf, hg]
  · refine (hJ'.2.2 J' F' hJ'.1 hJ'.2.1).unique ?_ (Category.comp_id F')
    change F' ≫ hom g ≫ hom f = F'
    rw [← Category.assoc, hg, hf]

/-- **A Jacobian pair is an Albanese pair**, granted `CurveJacobianFactorizationStatement`: the
existence of factorizations is that statement, and their uniqueness is
`curveJacobianHomExtStatement` (Milne, *Jacobian varieties*, Proposition 6.4 and
Remark 6.5). -/
theorem IsCurveJacobianPair.isAlbanese {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] (hE : CurveJacobianFactorizationStatement.{u})
    {J : AbelianScheme (Spec (.of k))} {F : pullback c c ⟶ J.X.left}
    (hJF : IsCurveJacobianPair c J F) : IsAlbanese c J F := by
  refine ⟨IsCurveJacobianPair.comp_hom c hJF, IsCurveJacobianPair.diagonal_comp c hJF,
    fun B φ hφ₁ hφ₂ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hE k C c J F hJF B φ hφ₁ hφ₂
  exact ⟨f, hf, fun g hg ↦ curveJacobianHomExtStatement k C c J F hJF B g f (hg.trans hf.symm)⟩

/-- `CurvePicardZeroAlbaneseStatement` follows from `CurveJacobianFactorizationStatement`, the
existence half of Milne, *Jacobian varieties*, Proposition 6.4 and Remark 6.5: every morphism
`C ×_k C ⟶ B` to an abelian variety that vanishes on the diagonal factors through the map
`(P₁, P₂) ↦ [P₁] - [P₂]` of a Jacobian pair. -/
def CurvePicardZeroAlbaneseReductionStatement : Prop :=
  CurveJacobianFactorizationStatement.{u} → CurvePicardZeroAlbaneseStatement.{u}

/-- The implication `CurvePicardZeroAlbaneseReductionStatement`: a Jacobian pair `(J', F')`
exists and is an Albanese pair, so the Albanese variety `J` is isomorphic to `J'`, and `J'` is
isomorphic to the identity component `P` of the Picard scheme. -/
theorem curvePicardZeroAlbaneseReduction : CurvePicardZeroAlbaneseReductionStatement.{u} := by
  intro hE k _ C c J F P ⟨_, _, _⟩ hJ hP
  obtain ⟨J', F', hJF'⟩ := exists_isCurveJacobianPair c
  obtain ⟨φ⟩ := hJ.nonempty_iso (IsCurveJacobianPair.isAlbanese c hE hJF')
  obtain ⟨ψ⟩ := IsCurveJacobianPair.nonempty_iso_of_isPicardIdentityComponent c hJF' hP
  exact ⟨(⟨φ.hom, φ.inv, φ.hom_inv_id, φ.inv_hom_id⟩ :
    J.toCommGroupScheme ≅ J'.toCommGroupScheme) ≪≫ ψ⟩

end Langlands.AbelianScheme

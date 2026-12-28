import Langlands.Endoscopy.Weighted.FacetOriginMatrices

/-! # A common integral matrix for the two origin tori -/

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

local instance torusAffineExtension {L L' : Type u} [Field L] [Field L'] [Algebra L L']
    {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap L L')).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap L L'))
  infer_instance

/-- An integral multiplicative assignment on the character lattice gives two
torus points whose pinned matrices come from one invertible integral matrix. -/
def OriginTorusMatricesStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {S : SplitChart R k} (T : OriginMatrices C S)
    (f : D.X → sepClosureIntegers F), f 0 = 1 → (∀ χ ψ, f (χ + ψ) = f χ * f ψ) →
    ∃ (g : Matrix.GeneralLinearGroup (Fin T.n) (sepClosureIntegers F))
      (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
      (h' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp (AlgebraicClosure k)),
      (∀ χ, (Lie.characterValue (C.L.weight χ) h : SeparableClosure F) = (f χ : SeparableClosure F)) ∧
      (∀ χ, (Lie.characterValue (S.L.weight χ) h' : AlgebraicClosure k) = B.integerResidue (f χ)) ∧
      modelMatrix (p := C.originPin) T.generic (h ≫ C.originPin.inclusion.hom.hom) =
        Matrix.GeneralLinearGroup.map (algebraMap (sepClosureIntegers F) (SeparableClosure F)) g ∧
      modelMatrix (p := C.residuePin S) T.special (h' ≫ (C.residuePin S).inclusion.hom.hom) =
        Matrix.GeneralLinearGroup.map B.integerResidue g

end Langlands.Endoscopy.Weighted.Facet

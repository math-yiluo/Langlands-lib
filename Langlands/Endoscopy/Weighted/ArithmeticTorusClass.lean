import Langlands.Endoscopy.LocalDuality.TorusDuality
import Langlands.Geometry.Building.Kottwitz.TorusMap
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Ngo.Counting.UnramifiedComparison

/-! # Arithmetic Frobenius evaluation of the local torus class -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation

universe u

/-- The modified cocycle at `σ` descends to `a` over the maximal unramified
field, with Kottwitz image represented by `x` in inertia coinvariants. -/
def HasUnramifiedValue (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (σ : Gal(SeparableClosure F/F))
    (z : Cocycle Gal(SeparableClosure F/F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))
    (b : affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)))
    (a : torusKPoints F F T) (x : geometricCocharacters F (SeparableClosure F) T) : Prop :=
  affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) a =
    b⁻¹ * z.val σ * (σ • b) ∧
  (torusKottwitz F F T hT a).toAdd =
    inertiaProjection F (UnramifiedClosure F) (SeparableClosure F)
      (torusAction F (SeparableClosure F) T) x

set_option maxHeartbeats 900000 in
/-- The cup-normalized map is the positive valuation of the modified cocycle
at any arithmetic Frobenius lift, projected to full coinvariants. -/
def ArithmeticTorusClassStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let A := affinePoints T.toGrp (CommAlgCat.of F K)
    TrivialOnInertia I A ∧
    ∀ (z : Cocycle Gal(K/F) A) (hz : IsLocallyConstant z.val) (b : A),
      (∀ i : I, z.val i.val = b * (i.val • b)⁻¹) →
      (∃ a x, HasUnramifiedValue F T hT Fr z b a x) ∧
        ∀ a x, HasUnramifiedValue F T hT Fr z b a x →
          ∀ d, IsTorusClassMap F K T d →
            Coinvariants.mk (torusAction F K T) x = (d (lcClass z hz)).toAdd.val

end Langlands.Endoscopy.Weighted

import Langlands.Ngo.Counting.TorusComparison
import Langlands.Geometry.Building.Kottwitz.TorusMap
import Langlands.Galois.FiniteField.Frobenius

/-! # Geometric Frobenius twists in cup-normalized coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open LocalDuality StableOrbit TwistedConjugacy Ngo.Counting Representation
open GroupTheory Multiplicative

universe u v w

set_option maxHeartbeats 900000 in
/-- The component of an unramified point is its Kottwitz image. The same
cocharacter represents both images in the two inertia quotient presentations. -/
def IsKottwitzComponentMap (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) {R : Type v} [CommGroup R] {P : Type w} [CommGroup P]
    (j : fixedGroup (separableInertia F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))) →* R)
    (φ : R →* P) (q : P →* Multiplicative (Coinvariants
      ((torusAction F (SeparableClosure F) T).comp (separableInertia F).subtype))) : Prop :=
  let K := SeparableClosure F
  let Y := torusAction F K T
  ∀ a (a₀ : torusKPoints F F T),
    affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) a₀ = a.val →
    ∀ x, (torusKottwitz F F T hT a₀).toAdd =
      inertiaProjection F (UnramifiedClosure F) K Y x →
      q (φ (j a)) = ofAdd (Coinvariants.mk (Y.comp (separableInertia F).subtype) x)

set_option maxHeartbeats 900000 in
/-- On passing from geometric twists to torsion coinvariants one obtains
the inverse of the arithmetic class, with the corresponding character value. -/
def GeometricTorusClassStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (Fr : Gal(SeparableClosure F/F)),
    LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F] →
    let K := SeparableClosure F
    let I := separableInertia F
    let A := affinePoints T.toGrp (CommAlgCat.of F K)
    let Y := torusAction F K T
    ∀ (R : Type v) [CommGroup R] (P : Type w) [CommGroup P]
      (j : fixedGroup I A →* R) (s : P ≃* P) (φ : R →* P)
      (q : P →* Multiplicative (Coinvariants (Y.comp I.subtype))),
      IsKottwitzComponentMap F T hT j φ q →
      ∀ (e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s)),
        IsFrobeniusComparison I Fr j s φ e →
        ∀ (c : TwistCoinvariants s ≃* Multiplicative Y.Coinvariants),
          (∀ p x, q p = ofAdd (Coinvariants.mk (Y.comp I.subtype) x) →
            c (twistClass s p) = ofAdd (Coinvariants.mk Y x)) →
          ∀ (ct : CommGroup.torsion (TwistCoinvariants s) ≃* TorusClasses F K T),
            (∀ t, ofAdd (ct t).toAdd.val = c t.val) →
            ∀ d, IsTorusClassMap F K T d →
              ∀ y, ct (e y) = (d y)⁻¹ ∧
                ∀ κ : fixedDual Y, torsionRestriction Y κ (ct (e y)) =
                  torsionRestriction Y κ⁻¹ (d y)

end Langlands.Endoscopy.Weighted

import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Langlands.Endoscopy.LocalDuality.TorusDuality
import Langlands.Galois.FiniteField.Frobenius
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Detecting the inverse character on the unramified cubic norm torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj TensorProduct Classical
open ValuativeRel LocalGalois.Separable ClassFieldTheory.Local
open LocalDuality StableOrbit TwistedConjugacy Representation Multiplicative
open GroupScheme.TorusPointsTensorGalois

universe u

/-- Evaluation at a uniformizer of the ground field in geometric points. -/
def atUniformizer (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : cocharacterLattice (baseChanged F (SeparableClosure F) T)) :
    affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)) :=
  (coefficientEvaluation F (SeparableClosure F) T
    (Additive.ofMul (Units.map (algebraMap F (SeparableClosure F)).toMonoidHom
      (localUniformizer F)) ⊗ₜ[ULift.{u} ℤ] x)).toMul

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A transporter in the Weil restriction, its norm-one cocycle and the
two different values of an order-three character on the resulting class. -/
def UnramifiedCubicStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    let K := SeparableClosure F
    let E := finiteUnramifiedFieldOfDegree F 3 (by decide)
    letI : Module.Free (CommRingCat.of F) E := Module.Free.of_divisionRing F E
    let W := WeilGm.commGroupScheme (CommRingCat.of F) E
    let T := WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
    let Y := torusAction F K T
    ArithmeticUnramified F E ∧ Module.finrank F E = 3 ∧ IsTorus T.toGrp ∧
    Nat.card (TorusH1 F K T) = 3 ∧
    ∃ (Fr : Gal(K/F)) (hs : ∀ a : E, ((minpoly F a).map (algebraMap F K)).Splits)
      (ν : cocharacterLattice (baseChanged F K W))
      (x : cocharacterLattice (baseChanged F K T))
      (z : Cocycle Gal(K/F) (affinePoints T.toGrp (CommAlgCat.of F K)))
      (hz : IsLocallyConstant z.val) (κ : fixedDual Y),
      LocalGalois.SepClosed.absoluteResidueHom F K Fr =
        Galois.FiniteField.arithmeticFrobenius 𝓀[F] ∧
      (∀ τ, WeilGm.separableEmbeddingCocharacterEquiv F E K hs ν τ =
        if τ = E.val then 1 else 0) ∧
      x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (WeilGm.normOneιHom (CommRingCat.of F) E) = torusAction F K W Fr ν - ν ∧
      (∀ i : separableInertia F, z.val i.val = 1) ∧
      (∀ σ, affinePointsTarget T.toGrp (WeilGm.normOneι (CommRingCat.of F) E)
        (CommAlgCat.of F K) (z.val σ) =
          (atUniformizer F W ν)⁻¹ * (σ • atUniformizer F W ν)) ∧
      z.val Fr = atUniformizer F T x ∧
      z.val Fr⁻¹ = atUniformizer F T (-(Y Fr⁻¹ x)) ∧
      let y : TorusH1 F K T := lcClass z hz
      let ζ := κ.val (ofAdd x)
      orderOf ζ = 3 ∧ ζ ≠ ζ⁻¹ ∧
      ∃ d, IsTorusClassMap F K T d ∧ orderOf (d y) = 3 ∧
        (d y).toAdd.val = Coinvariants.mk Y x ∧
        torsionRestriction Y κ (d y) = ζ ∧
        torsionRestriction Y κ ((d y)⁻¹) = ζ⁻¹ ∧
        torsionRestriction Y κ⁻¹ (d y) = ζ⁻¹

end Langlands.Endoscopy.Weighted

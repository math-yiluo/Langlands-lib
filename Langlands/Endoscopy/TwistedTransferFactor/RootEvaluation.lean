import Langlands.Endoscopy.TwistedTransferFactor.FoldedNorm
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent

/-! # Evaluation of twisted root norms on the torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace SplittingFrame

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Points of the base changed torus over the splitting field. -/
abbrev TorusPoints (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp K

/-- Equality modulo the image of `1 - θ` on torus points. -/
def TwistEquivalent (θ : T ≅ T) (t t' : TorusPoints K T) : Prop :=
  ∃ u : TorusPoints K T, t * (u ≫ (CommGroupScheme.groupHom
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map θ.hom)).hom.hom) = t' * u

/-- Galois invariance of the class of the point modulo `1 - θ`. -/
def RationalModuloTwist (θ : T ≅ T) (t : TorusPoints K T) : Prop :=
  ∀ σ : K ≃ₐ[F] K, TwistEquivalent K θ t
    (EquivariantCharacterValueDescent.inverseConjugate F K T σ t)

variable {K} {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData F K G} {α : G ≅ G}
  {B : TwistedPinning d α} {θ : T ≅ T} {i : T.toGrp ⟶ G}
  {a : splitCharacters F K T → Kˣ} (X : SplittingFrame B θ i a)

/-- The value of the product of the absolute roots restricting to `x`. -/
def normValue (t : TorusPoints K T) (x : splitCharacters F K (subgroup θ)) : Kˣ :=
  Lie.characterValue (X.rootSum x) t

end SplittingFrame

open SplittingFrame

/-- The root norm is a fixed character compatible with Galois action and
negation. Evaluation descends modulo the twist and respects both operations
on rational classes. -/
def RootEvaluationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {α : G ≅ G} {B : TwistedPinning d α}
    {θ : T ≅ T} {i : T.toGrp ⟶ G} {a : splitCharacters F K T → Kˣ}
    (X : SplittingFrame B θ i a) (x : splitCharacters F K (subgroup θ)),
    let ρ := characterLattice.galoisRepresentation F K (subgroup θ)
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map θ.hom ≫ X.rootSum x = X.rootSum x ∧
    (∀ σ, characterLattice.galoisRepresentation F K T σ (X.rootSum x) = X.rootSum (ρ σ x)) ∧
    X.rootSum (-x) = -X.rootSum x ∧
    (∀ t t', TwistEquivalent K θ t t' → X.normValue t x = X.normValue t' x) ∧
    (∀ t, X.normValue t (-x) = (X.normValue t x)⁻¹) ∧
    ∀ t, RationalModuloTwist K θ t → ∀ σ : K ≃ₐ[F] K,
      (X.normValue t (ρ σ x) : K) = σ (X.normValue t x : K)

end Langlands.Endoscopy.TwistedTransferFactor

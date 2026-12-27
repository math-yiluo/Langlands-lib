import Langlands.Ngo.FullPicardAction
import Langlands.Ngo.Counting.FiniteKernelMass

/-! # Full and neutral local masses for the completed Lie cosets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Counting GroupTheory GroupoidCardinality Endoscopy.LocalDuality
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u

namespace CosetFibre
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {J : CommGroupScheme (Spec (.of F))} {d : ReductiveLieOrbit J}
  {M : IntegralModel ↥𝒪[F] F J.toGrp}
  {L : Type u} [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L]
  {ρ : L ≃ₐ[F] L} {hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L)} (A : CosetFibre d M L ρ hρ)
local notation "s" => picardAut M L ρ hρ
local notation "Y" => torusAction F (SeparableClosure F) J

/-- Character on torsion twist classes, in the fibre coordinates and with
exactly the inverse parameter of `weighted`. -/
def torsionCharacter (ξ : fixedDual Y) : CommGroup.torsion (TwistCoinvariants s) →* ℂˣ :=
  ((onCoinvariants Y ξ⁻¹).comp A.coordinates.toMonoidHom).comp
    (CommGroup.torsion (TwistCoinvariants s)).subtype

/-- Passage to the full quotient preserves stable mass. For inverse parameters
it gives the full weighted mass upon descent and zero otherwise. -/
def HasFullMass (h : GroupoidCardinality.IsFinite A.twists) (N : IntegralModel ↥𝒪[F] F J.toGrp) : Prop :=
  let t := picardAut N L ρ hρ
  ∃ (a : MulAction (PicardPoints N L) (LieCosets d L)),
    letI := a
    CosetLaws d N L ρ a A.frob ∧
    ∃ (ht : ∀ p m, A.frob (p • m) = t p • A.frob m)
      (g : GroupoidCardinality.IsFinite (TwistedGroupoid t A.frob ht))
      (cl : Weight (TwistedGroupoid t A.frob ht) (CommGroup.torsion (TwistCoinvariants t)))
      (r : CommGroup.torsion (TwistCoinvariants s) →* CommGroup.torsion (TwistCoinvariants t)),
      (∀ z, (cl.val z).val = twistClass t z.back.twist) ∧ Function.Surjective r ∧
      (∀ b j, b.val = twistClass s (picardClass M L j) →
        (r b).val = twistClass t (picardClass N L j)) ∧
      stableCard h = stableCard g ∧
      ∀ ξ : fixedDual Y,
        (∀ χ : CommGroup.torsion (TwistCoinvariants t) →* ℂˣ,
          χ.comp r = A.torsionCharacter ξ → A.weighted h ξ = weightedCard g (classWeight cl χ)) ∧
        ((¬ ∃ χ : CommGroup.torsion (TwistCoinvariants t) →* ℂˣ, χ.comp r = A.torsionCharacter ξ) →
          A.weighted h ξ = 0)

end CosetFibre

/-- The local comparison of full and neutral twisted counts over the completed
unramified field, for a relative component model with full integral conjugation. -/
def FullPicardMassStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
    (D : RelativeComponentModelData ↥𝒪[F] F J.toGrp) (d : ReductiveLieOrbit J)
    (δ : Gal(inertiaFixedField F/F)),
    let L := CompletedField F
    let ρ := completedFieldAut F δ
    ∀ (hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L)),
      IntegralConjugation d D.full L →
      ∀ (A : CosetFibre d D.neutral L ρ hρ) (h : GroupoidCardinality.IsFinite A.twists),
        A.HasFullMass h D.full

end Langlands.Ngo

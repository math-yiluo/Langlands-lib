import Langlands.Ngo.Counting.TorusKernel
import Langlands.Ngo.Counting.PicardPoints
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # Neutral subgroup comparison on the completed disc -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Counting
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {J K : CommGroupScheme (Spec (.of F))}

/-- Endoscopic integral subgroup pulled back to the ambient loop group. -/
def completedTransport (N : IntegralModel ↥𝒪[F] F K.toGrp) (f : J.toGrp ⟶ K.toGrp) :
    Subgroup (rationalPoints (baseChanged F (CompletedField F) J.toGrp)) :=
  (N.baseChangeValued (CompletedField F)).integralPoints.comap
    (rationalPoints.map ((GroupScheme.baseChange (baseMap F (CompletedField F))).map f))

/-- Geometric inclusion and a one-dimensional coordinate on the image of
the larger integral subgroup in the smaller model's Picard quotient. -/
def HasTorusQuotient (k : Type u) [Field k] [Finite k]
    (M : IntegralModel ↥𝒪[F] F J.toGrp) (N : IntegralModel ↥𝒪[F] F K.toGrp)
    (f : J.toGrp ⟶ K.toGrp) (σ : PicardPoints M (CompletedField F) ≃*
      PicardPoints M (CompletedField F)) (split : Bool) : Prop :=
  let T := completedTransport N f
  let A := T.map (picardClass M (CompletedField F))
  (M.baseChangeValued (CompletedField F)).integralPoints ≤ T ∧
    Nonempty (TorusCoordinate k (P := PicardPoints M (CompletedField F))
      (B := PicardPoints M (CompletedField F) ⧸ A) (QuotientGroup.mk' A) σ split)

/-- The neutral index in the two geometric situations in Ngô §§8.5.8–9. -/
def CompletedNeutralIndexStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (J K : CommGroupScheme (Spec (.of F))) [IsAffine J.X.left]
    (M : IntegralModel ↥𝒪[F] F J.toGrp) (N : IntegralModel ↥𝒪[F] F K.toGrp)
    (f : J.toGrp ⟶ K.toGrp) (_ : M.IsSmooth) [GeometricallyConnected M.group.X.hom],
    let L := CompletedField F
    let S := M.integralPoints
    let T := N.integralPoints.comap (rationalPoints.map f)
    ((M.baseChangeValued L).integralPoints = completedTransport N f → S = T) ∧
    ∀ (Fr : Gal(SeparableClosure F/F)),
      LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
        Galois.FiniteField.geometricFrobenius 𝓀[F] →
      let ρ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
      ∀ (hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
        (k : Type u) [Field k] [Finite k] (split : Bool),
        HasTorusQuotient k M N f (picardAut M L ρ hρ) split →
        S ≤ T ∧ S.relIndex T = (if split then Nat.card k - 1 else Nat.card k + 1) ∧
        ∀ Z : Subgroup (rationalPoints J.toGrp), Z ≤ S →
          Z.relIndex T = Z.relIndex S * (if split then Nat.card k - 1 else Nat.card k + 1)

end Langlands.Ngo.Counting

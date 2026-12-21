import Langlands.Endoscopy.TwistedTransferFactor.Setup
import Langlands.Endoscopy.SimultaneousTransfer.Auxiliary

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {θ : G ≅ G} {β : H ≅ H}

/-- The image of the geometric class of `γH` under KS `𝒜_{H/G}`, as a set of points.
The ordinary target is given by `β = 1` and `N.e' = 1`. -/
def classImage (N : NormChart θ β) (γH : rationalPoints H) : Set (rationalPoints G) :=
  {p | N.Related γH p}

/-- Strong G-regularity refers to the full geometric stabilizer in G. -/
def StronglyGRegular (N : NormChart θ β) (γH : rationalPoints H) : Prop :=
  ∃ p ∈ classImage N γH, GeometricallyStrong θ p

/-- Geometric part of KS §3.3 in norm coordinates. The image is defined precisely on
semisimple classes and is a single semisimple twisted class there. -/
def GeometricNormStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H) (N : NormChart θ β), N.WeylCompatibility →
    ∀ γH : rationalPoints H,
      ((classImage N γH).Nonempty ↔ PreservesPair β γH) ∧
      (∀ y, classImage N ((rationalTwist β).conj y γH) = classImage N γH) ∧
      ∀ p ∈ classImage N γH, PreservesPair θ p ∧
        classImage N γH = Set.range (fun x => (rationalTwist θ).conj x p) ∧
        (StronglyGRegular N γH ↔ GeometricallyStrong θ p)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure K)

/-- The rational points of the geometric image. This set may be empty. -/
def normFiber (N : NormChart ((bc).mapIso θ) ((bc).mapIso β)) (γH : rationalPoints H) :
    Set (rationalPoints G) :=
  {p | baseChangeBasePoint (toAlgebraicClosure K) G p ∈
    classImage N (baseChangeBasePoint (toAlgebraicClosure K) H γH)}

/-- KS §3.3 on geometric classes and on rational points of strongly G-regular classes. -/
def NormStatement : Prop :=
  GeometricNormStatement.{u} ∧
  ∀ {F : Type u} [Field F] [CharZero F]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (θ : G ≅ G) (β : H ≅ H)
    (N : NormChart ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso β)), N.WeylCompatibility →
    ∀ γH : rationalPoints H,
      (∀ γH', geometricConjugate β γH γH' → normFiber N γH' = normFiber N γH) ∧
      (StronglyGRegular N (baseChangeBasePoint (toAlgebraicClosure F) H γH) →
        normFiber N γH = ∅ ∨ ∃ p, StronglyRegular θ p ∧
          normFiber N γH = {q | geometricConjugate θ p q})

end Langlands.Endoscopy.TwistedTransferFactor

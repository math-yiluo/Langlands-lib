import Langlands.Endoscopy.LocalDuality.TorusCup

/-! # Descent of splitting cocycles to the fixed torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme LocalDuality TwistedConjugacy

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace FixedTorus

abbrev Points (K : Type u) [Field K] [Algebra F K] (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  affinePoints T.toGrp (CommAlgCat.of F K)

abbrev Cycle (K : Type u) [Field K] [Algebra F K] (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Cocycle (K ≃ₐ[F] K) (Points K T)

/-- The homomorphism on points, used also for the action of the twist. -/
def onPoints (K : Type u) [Field K] [Algebra F K] (f : S ⟶ T) : Points K S →* Points K T :=
  affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)

/-- The embedding identifies `S(K)` with the fixed points in `T(K)`. -/
structure Model (K : Type u) [Field K] [Algebra F K] (θ : T ≅ T) (i : S ⟶ T) : Prop where
  torus : IsTorus T.toGrp
  fixedTorus : IsTorus S.toGrp
  injective : Function.Injective (onPoints K i)
  range : ∀ t, onPoints K θ.hom t = t ↔ ∃ s, onPoints K i s = t

def Lifts (i : S ⟶ T) (z : Cycle K T) (w : Cycle K S) : Prop :=
  ∀ σ, onPoints K i (w.val σ) = z.val σ

/-- The change of representative must itself be implemented by a fixed point. -/
def FixedBoundary (θ : T ≅ T) (z z' : Cycle K T) : Prop :=
  ∃ t, onPoints K θ.hom t = t ∧ ∀ σ, z'.val σ = t⁻¹ * z.val σ * σ • t

end FixedTorus

open FixedTorus

/-- Existence and comparison of the refined classes before evaluation against a dual point. -/
def FixedCocycleStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {θ : T ≅ T} {i : S ⟶ T},
    Model K θ i → ∀ (z : Cycle K T) (hz : IsLocallyConstant z.val),
      ((∀ σ, onPoints K θ.hom (z.val σ) = z.val σ) ↔ ∃! w, Lifts i z w) ∧
      ∀ (w : Cycle K S), Lifts i z w → ∃ hw : IsLocallyConstant w.val,
        torusH1Map F K i (lcClass w hw) = lcClass z hz ∧
        ∀ (z' : Cycle K T) (w' : Cycle K S), Lifts i z' w' → ∀ hw',
          lcClass w hw = lcClass w' hw' ↔ FixedBoundary θ z z'

end Langlands.Endoscopy.TwistedTransferFactor

import Langlands.Stabilization.Global.HeckeCasimir
import Langlands.Stabilization.Global.HeckeFamilyCount

/-! # Canonical resolutions on a family of simple endoscopic groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global

variable {F : Type} [Field F] [NumberField F]

/-- On a compact canonical quotient, localization follows from compactness. -/
def HeckeDiscrete.SpectralFrame.ofCompact {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    [CompactSpace (CanonicalQuotient F X.G)] (hN : D.CommonNorms)
    {m : ℕ} {Z : Fin m → smoothModel F D.atInfinity.1.dim} {I : Finset (Fin m)}
    (hZ : AdaptedFrame D.atInfinity.1.smooth X.D.K Z I)
    (hB : D.atInfinity.1.HasCartanCasimir Z I) : D.SpectralFrame where
  common := hN
  m := m
  Z := Z
  J := I
  adapted := hZ
  casimir := hB
  mass := canonicalHalfMass_of_compact D.reductive

namespace HeckeSystem.SimpleFamily

universe u i w

variable {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- One compatible frame on each simple group, independent of radius,
Hecke label and test bound. -/
abbrev Frames := ∀ e : J.simple, (J.stage e).D.SpectralFrame

namespace Frames

variable {J} (R : J.Frames) (t : ℝ) (c : Z.U.CA Z.D)

def resolutions : J.Resolutions where
  dim e := (J.stage e).D.atInfinity.1.dim
  smooth e := (J.stage e).D.atInfinity.1.smooth
  spectrum e := (R e).spectrum

theorem spectralBounds : R.resolutions.SpectralBounds t c :=
  fun e b => (R e).spectralBound (B.M e.val).T.transfer.val t c b

include R in
theorem bounded : J.Bounded t c :=
  R.resolutions.bounded t c (R.spectralBounds t c)

include R in
theorem characterInputs
    (hi : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c →
      ∀ M : J.Models t c, (J.expansion t c M).Isolates) :
    J.CharacterInputs :=
  R.resolutions.characterInputs (fun t _ c _ => R.spectralBounds t c) hi

end Frames
end HeckeSystem.SimpleFamily
end Langlands.Stabilization.Global

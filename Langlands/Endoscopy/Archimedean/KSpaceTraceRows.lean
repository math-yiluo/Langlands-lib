import Langlands.Endoscopy.Archimedean.KSpaceCompactImage
import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer
import Langlands.Endoscopy.GeometricTransfer.KContinuousTransfer

/-! # Spectral rows from matching tests on the real components -/

noncomputable section
open AlgebraicGeometry
set_option autoImplicit false
namespace Langlands.Endoscopy.Archimedean.CompactTransfer.Real
open GeometricTransfer PW.Levi PW.Levi.Characters
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean GeometricTransfer.RealStable
attribute [local instance] KOrbital.indexFintype

universe x l i b c z w a e

variable {K : MW.KSpace} (C : KOrbital.Data K) (Y : RealStable)
  (R : ∀ i, (C i).Rows Y.E)

/-- Componentwise raw transfer, agreement of normalizations, and determination
on the common regular set via continuity and density. -/
def RegularMatching (C : KOrbital.Data K) (Y : RealStable) [IsAffineHom Y.J.X.hom]
    (R : ∀ i, (C i).Rows Y.E) : Prop :=
  (∀ i, KOrbital.Component.SameRoots Y.T (C i) (R i)) ∧
  (∀ i, KOrbital.Component.RawExists Y.S Y.W (C i) (R i)) ∧
  (∀ g, Continuous (fun p => ArchIntegrals.stable Y.S Y.W Y.k Y.T p g)) ∧
  Dense (KOrbital.regular C R)

/-- The normalized equations of a single component on its own regular rows. -/
def ComponentMatches (i : K.family.Index) (f : (C i).orbital.tests.Test)
    (g : Y.orbital.tests.Test) : Prop :=
  let m := KOrbital.Component.matching Y.S Y.W Y.k Y.T (C i) (R i)
  ∀ p : m.regular, Y.orbital.tests.orbital p.val g = m.row p f

/-- An expansion of a stable functional on the transfer of each component,
expressed directly on pairs of matching tests. -/
def MatchedTrace (k : Compacts C) {X : Type x}
    (M : ∀ i, TraceModel.{0,0,x,l,i,b,c,z,w,a,e} (tests C k i) X)
    (q : X) (χ : Y.SI →ₗ[ℂ] ℂ) : Prop :=
  ∀ i, ∃ F ∈ eigenSpan (M i).C (M i).Φ q,
    ∀ f g, ComponentMatches C Y R i f g → χ (Y.orbital.proj g) = F f

/-- The common transfer is the stable sum on any component matches. Its
spectral rows follow from the corresponding identities on matching pairs. -/
def KSpaceTraceRowsStatement : Prop :=
  ∀ {K : MW.KSpace} (C : KOrbital.Data K) (Y : RealStable) [IsAffineHom Y.J.X.hom]
    (R : ∀ i, (C i).Rows Y.E), RegularMatching C Y R →
    let m := KOrbital.matching C Y.S Y.W Y.k Y.T R
    (∃! L : KOrbital.I C →L[ℂ] Y.SI, m.IsTransfer L.toLinearMap) ∧
    ∀ L : KOrbital.I C →L[ℂ] Y.SI, m.IsTransfer L.toLinearMap →
      (∀ (f : ∀ i, (C i).orbital.tests.Test) (g : K.family.Index → Y.orbital.tests.Test),
        (∀ i, ComponentMatches C Y R i (f i) (g i)) →
        L ((KOrbital.invariant C).proj f) = ∑ i, Y.orbital.proj (g i)) ∧
      ∀ (k : Compacts C) {X : Type x}
        (M : ∀ i, TraceModel.{0,0,x,l,i,b,c,z,w,a,e} (tests C k i) X)
        (q : X) (χ : Y.SI →ₗ[ℂ] ℂ), MatchedTrace C Y R k M q χ →
        (fun f => χ (L ((KOrbital.invariant C).proj f))) ∈
          eigenSpan (combinedCharacters M) (combinedTransform M) q

end Langlands.Endoscopy.Archimedean.CompactTransfer.Real

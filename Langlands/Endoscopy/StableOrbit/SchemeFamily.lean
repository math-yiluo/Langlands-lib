import Langlands.Endoscopy.StableOrbit.OrbitalProof
import Langlands.Endoscopy.StableOrbit.FixedStabilizer
import Langlands.Endoscopy.StableOrbit.NormalizedFamily
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.GroupScheme.AffinePointTopologicalGroup

/-! # Normalized orbital families from group schemes over local fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology MulAction MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.StableOrbit

open Langlands.GroupScheme GaloisPointComparison GaloisCocycle ActionStabilizer
open Langlands.AlgebraicGeometry.PointTopology TwistedConjugacy

variable {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L]
  {G : GroupScheme (Spec (CommRingCat.of k))} {Z : Over (Spec (CommRingCat.of k))}
  (b : SchemeAction G Z) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z)
  [IsSeparated Z.hom] {J : GroupScheme (Spec (CommRingCat.of k))} (j : J ≅ fibreGroup b x)

local notation "B" => G.affinePoints (CommAlgCat.of k L)
local notation "F" => (fixedGroup (L ≃ₐ[k] L) B)

/-- Extension to geometric points followed by the given stabilizer identification. -/
def sectionIsotropy :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    rationalPoints J →* isotropy B (fixedSection L x) :=
  (coefficientStabilizerEquiv L b x j).toMonoidHom.comp
    ((GaloisPoint.extend k L J).comp (rationalCoeffEquiv k J).toMonoidHom)

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [TopologicalSpace L] [IsTopologicalRing L] [T2Space L] [IsGalois k L]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine J.X.left]
  [LocallyOfFiniteType J.X.hom] [IsCommMonObj J.X] (h : IsInducing (algebraMap k L))

local instance coeffTopology : TopologicalSpace B := G.affinePointsTopologicalSpace _
local instance : IsTopologicalGroup B := affinePointsIsTopologicalGroup G (CommAlgCat.of k L)
local instance : T2Space B := affinePointsT2Space G (CommAlgCat.of k L)
local instance baseTopology : TopologicalSpace (rationalPoints J) := rationalPointTopology k J.X
local instance baseMeasurable : MeasurableSpace (rationalPoints J) := borel _
local instance coeffMeasurable : MeasurableSpace F := borel _
local instance : BorelSpace (rationalPoints J) := ⟨rfl⟩
local instance : BorelSpace F := ⟨rfl⟩
local instance : IsTopologicalGroup (rationalPoints J) := rationalPoint_isTopologicalGroup k J

omit [IsTopologicalRing L] [T2Space L] in
private theorem fixedLocallyCompact (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (h : IsInducing (algebraMap k L)) :
    LocallyCompactSpace (fixedGroup (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L))) := by
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  let := rationalPoint_locallyCompactSpace k G
  exact (GaloisPoint.rationalFixedHomeomorph k L G h).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace

variable (dg : Measure (fixedGroup (L ≃ₐ[k] L) (G.affinePoints (CommAlgCat.of k L))))
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (dt : Measure (rationalPoints J)) [dt.IsHaarMeasure]

include h in
omit [dg.IsMulRightInvariant] in
private theorem fixedRegular : dg.Regular := by
  let := fixedLocallyCompact L G h
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X
  let := rationalPoint_secondCountableTopology k G
  have : SecondCountableTopology F :=
    (GaloisPoint.rationalFixedHomeomorph k L G h).symm.toHomeomorph.isEmbedding.secondCountableTopology
  infer_instance

set_option maxHeartbeats 800000 in
/-- Quotient measures constructed using the scheme stabilizer and the two input Haar measures. -/
def sectionFamily :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    OrbitalFamily B (fixedSection L x) := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  let := fixedLocallyCompact L G h
  have := fixedRegular L h dg
  have := ((rationalPointHaarRegularity k J).2 dt inferInstance).1
  exact @normalizedFamily (L ≃ₐ[k] L) B (cover k L ⟶ Z) _ _ _ (galoisOnSections L Z)
    (actionOnSections L b) (fixedSection L x) (galoisOnSections_distrib L b) (commute_isotropy L b x j)
    _ _ (isClosed_coefficient_stabilizer L b (fixedSection L x).val)
    _ _ _ _ _ _ _ _ _ _ (fixedStabilizerHomeomorph L b x h j) dg _ _ _ dt _ _ _

set_option maxHeartbeats 800000 in
/-- These measures are normalized by the actual map from rational points of `J`
to the geometric stabilizer. -/
theorem sectionFamily_isNormalized :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    IsNormalized B (fixedSection L x) (sectionIsotropy L b x j) dg dt
      (sectionFamily L b x j h dg dt) := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  let := fixedLocallyCompact L G h
  have := fixedRegular L h dg
  have := ((rationalPointHaarRegularity k J).2 dt inferInstance).1
  have he : sectionIsotropy L b x j = (toIsotropy B (fixedSection L x)).comp
      (fixedStabilizerHomeomorph L b x h j).toMonoidHom := by
    apply MonoidHom.ext
    intro p
    exact Subtype.ext (coefficientStabilizerEquiv_extend L b x j h p)
  rw [he]
  exact @normalizedFamily_isNormalized (L ≃ₐ[k] L) B (cover k L ⟶ Z) _ _ _ (galoisOnSections L Z)
    (actionOnSections L b) (fixedSection L x) (galoisOnSections_distrib L b) (commute_isotropy L b x j)
    _ _ (isClosed_coefficient_stabilizer L b (fixedSection L x).val)
    _ _ _ _ _ _ _ _ _ _ (fixedStabilizerHomeomorph L b x h j) dg _ _ _ dt _ _ _

/-- The stable orbital integral for a scheme action and the supplied measures. -/
def stableSectionIntegral :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    ∀ [Finite (RationalClasses B (fixedSection L x))], ((cover k L ⟶ Z) → ℂ) → ℂ := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  intro hf
  exact stableOrbitalIntegral B (fixedSection L x) (sectionFamily L b x j h dg dt)

set_option maxHeartbeats 800000 in
/-- Under orbital transport, every normalized choice computes this same integral. -/
theorem stableSectionIntegral_eq (transport : OrbitalTransportStatement.{u,u,u,u})
    (hl : ∀ g : B, IsLocallyConstant (fun σ : L ≃ₐ[k] L => σ • g)) :
    letI := galoisOnSections L Z
    letI := actionOnSections L b
    ∀ [Finite (RationalClasses B (fixedSection L x))] (A : OrbitalFamily B (fixedSection L x)),
      IsNormalized B (fixedSection L x) (sectionIsotropy L b x j) dg dt A →
      ∀ f, stableSectionIntegral L b x j h dg dt f = stableOrbitalIntegral B (fixedSection L x) A f := by
  let := galoisOnSections L Z
  let := actionOnSections L b
  intro hf A ha f
  let := fixedLocallyCompact L G h
  have ht := transport (L ≃ₐ[k] L) B (cover k L ⟶ Z) (fixedSection L x)
    (rationalPoints J) (sectionIsotropy L b x j) (fun _ _ => commute_isotropy L b x j _ _)
    dg dt _ A (sectionFamily_isNormalized L b x j h dg dt) ha
  exact (@orbitalIndependence (L ≃ₐ[k] L) B (cover k L ⟶ Z) _ _ _ (galoisOnSections L Z)
    (actionOnSections L b) _ (galoisOnSections_distrib L b) (fixedSection L x) hf hl _ A ht
    (fun _ => 1) f).2.1

end Langlands.Endoscopy.StableOrbit

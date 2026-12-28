import Langlands.Endoscopy.SimultaneousTransfer.NormVolume
import Langlands.Endoscopy.SimultaneousTransfer.RepresentativePatch

/-! # Regular branches along proper families of norm diagrams -/
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
open private RegularSlice.continuous_det RegularSlice.continuous_adjoint
  from Langlands.Endoscopy.SimultaneousTransfer.StableDiscriminant
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  {T : Type v} [TopologicalSpace T]

namespace LocalMatching
variable (A : LocalMatching X Y)

/-- A family of regular matches admitting common conjugators with the central pair,
with joint properness of the family of full orbit maps. -/
structure NormTrack (δ : T → Regular Y.φ) (p : T → Regular X.α) (a : T) where
  common : ∀ t, A.N.SameConjugators (Y.E.project (δ t).val) (Y.E.project (δ a).val)
    (p t).val (p a).val
  proper : IsProperMap
    (fun z : T × LeftQuotient ((rationalTwist X.α).centralizer (p a).val) =>
      (z.1, cosetOrbit (rationalTwist X.α) (p z.1).val
        ((common z.1).centralizer (X.D.model (p z.1)) (X.D.model (p a))).ge z.2))

namespace NormTrack
variable {A} {δ : T → Regular Y.φ} {p : T → Regular X.α} {a : T}
  (B : A.NormTrack δ p a)
include B

theorem continuous : Continuous (fun t => (p t).val) := by
  let c := leftQuotientMap ((rationalTwist X.α).centralizer (p a).val) 1
  have h := B.proper.continuous.snd.comp (continuous_id.prodMk (continuous_const (y := c)))
  convert h using 1
  funext t
  exact (twistedSpace_conj_one (rationalTwist X.α) (p t).val).symm

theorem continuous_det :
    Continuous (fun t => movingDet (adjointDifferential X.α (p t).val)) := by
  obtain ⟨d, hd, he⟩ := RegularSlice.continuous_det (adjointDifferential X.α)
    (RegularSlice.continuous_adjoint X.α) (p a).val
  apply (hd.comp B.continuous).congr
  intro t
  apply he
  let m := X.D.model (p a)
  have ht : (endomorphismFixedSubgroup (adjointAt X.α (p t).val).hom).IsRepresentedBy m.i := by
    rw [(B.common t).fixed_source (X.D.model (p t)) m]
    exact m.represents
  rw [fixedTangent X.G X.α _ m.Z m.i m.represents, fixedTangent X.G X.α _ m.Z m.i ht]

/-- The exact matching pair along this track. -/
def pair (t : T) : A.N.Pairs Y.E := by
  refine ⟨(δ t, (p t).val), ?_⟩
  obtain ⟨x, y, r, s, hp, hd, _, _⟩ := B.common t
  have hr : A.N.Related (Y.E.project (δ t).val) (p t).val := ⟨r, x, y, hp, hd⟩
  exact ⟨⟨_, hr, (X.D.model (p t)).geometric⟩, (p t).property, hr⟩

variable [CharZero F]

/-- Use the central full orbital measure at every parameter. -/
def fullTrack : X.D.FullTrack p a where
  H := (rationalTwist X.α).centralizer (p a).val
  sub t := ((B.common t).centralizer (X.D.model (p t)) (X.D.model (p a))).ge
  m := X.D.full (p a)
  agree := Eventually.of_forall fun t => A.full_eq (B.common t)
  proper := B.proper
  continuous := B.continuous_det.continuousAt
  nonzero := (X.D.model (p a)).semisimple.movingDet_ne_zero X.D.reductive X.D.finiteOrder

end NormTrack

/-- A compact representative patch with proper norm tracks gives a branch
once the relative factor data vary along the resulting matching pairs. -/
def branchOfNormPatch [CharZero F] [T2Space T] [LocallyCompactSpace T]
    (a : T) (point : T → A.N.rows Y.E) (continuous : ContinuousAt (fun t => (point t).val) a)
    (R : ∀ d : A.N.rows Y.E, A.N.Representatives Y.E d.val)
    (K : RepresentativePatch (fun t => (R (point t)).reps) a)
    (track : ↥(R (point a)).reps → T → Regular X.α)
    (center : ∀ j, track j a = j.val)
    (mem : ∀ j, ∀ᶠ t in 𝓝 a, track j t ∈ (R (point t)).reps)
    (B : ∀ j, A.NormTrack (fun t => (point t).val) (track j) a)
    (variation : ∀ j, Nonempty (A.A.relative.Variation (B j).pair a)) : A.Branch a :=
  A.branchOfPatch a point continuous R K track center mem
    (fun j => ⟨(B j).pair, Eventually.of_forall fun _ => rfl, variation j⟩)
    (fun j => (B j).fullTrack)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

import Langlands.Endoscopy.SimultaneousTransfer.MatchedSlice
import Langlands.Endoscopy.SimultaneousTransfer.OrbitFactors
import Langlands.Endoscopy.SimultaneousTransfer.NormAuxiliaryRegular
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal

/-! # Matching on a neighborhood of a rationally matched row -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Strong auxiliary rows admitting a rational source point. -/
def matchedRows : Set (A.N.rows Y.E) := {d | (A.N.locus Y.E d.val).Nonempty}

variable [CharZero F]

/-- A conjugation invariant assertion near a row can be checked in its slice. -/
theorem near_of_slice (d : A.N.rows Y.E) (P : A.N.rows Y.E → Prop)
    (inv : ∀ b c, geometricConjugate Y.φ b.val.val c.val.val → P b → P c)
    (slice : ∀ᶠ q in 𝓝 d.val.val, ∀ b : A.N.rows Y.E, b.val.val = q →
      RegularSlice.Same d.val b.val → P b) : ∀ᶠ b in 𝓝 d, P b := by
  have hJ := Y.E.upstairs.isConnectedReductive
  have : IsAffineHom Y.J.X.hom := hJ.isAffineHom
  have h := RegularSlice.near hJ Y.E.innerUp d.val slice
  have hc : Continuous (fun b : A.N.rows Y.E => b.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  filter_upwards [(hc.tendsto d).eventually h] with b hb
  obtain ⟨q, hq, hs, g, hg⟩ := hb
  have he : geometricConjugate Y.φ q b.val.val := by
    apply (StableRepresentatives.geometricConjugate_iff _ _ _).mpr
    refine ⟨GaloisPointComparison.rationalExtend F (AlgebraicClosure F) Y.J g, ?_⟩
    rw [← StableRepresentatives.conj_ext, hg]
  have ht := A.N.strong_geometric (Y.E.geometric_project he.symm) b.property
  let c : A.N.rows Y.E := ⟨⟨q, Y.E.regular_of_strong A.N ht⟩, ht⟩
  exact inv c b he (hq c rfl hs)

theorem isOpen_matchedRows : IsOpen A.matchedRows := by
  apply isOpen_iff_mem_nhds.mpr
  intro d hd
  obtain ⟨p, hp⟩ := hd
  obtain ⟨L⟩ := A.normLift d.val ⟨p, hp.2.1⟩ hp
  apply A.near_of_slice d (· ∈ A.matchedRows)
  · intro b c he
    change (A.N.locus Y.E b.val).Nonempty → (A.N.locus Y.E c.val).Nonempty
    rw [A.A.locus_eq b.val c.val 1 (by rw [map_one, one_mul]; exact he)]
    exact id
  filter_upwards [L.nearby] with q hq
  intro b hb hs
  exact ⟨_, L.mem_locus (hq b hb hs)⟩

theorem near_matched_row (var : A.SliceVariation) (d : A.N.rows Y.E) (hd : d ∈ A.matchedRows)
    (f : X.tests.Test) : ∀ᶠ b : A.N.rows Y.E in 𝓝 d, A.rows.row b f = A.rows.row d f := by
  obtain ⟨p, hp⟩ := hd
  obtain ⟨L⟩ := A.normLift d.val ⟨p, hp.2.1⟩ hp
  refine A.near_of_slice d (fun b => A.rows.row b f = A.rows.row d f) ?_ (L.near_row var d rfl f)
  intro b c he hb
  have h := matchingCovariance orbitalCharacter X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S A.A
    A.measures X.d Y.s (fun j => NormData.consistent (A.reps j))
    (fun j => NormData.consistent (A.reps j)) b c 1 (by rw [map_one, one_mul]; exact he)
  simp only [map_one, inv_one, Units.val_one, one_smul] at h
  exact (DFunLike.congr_fun h f).trans hb

/-- One test function solves every matching equation in some neighborhood of the row. -/
theorem matches_near (var : A.SliceVariation) (d : A.N.rows Y.E) (hd : d ∈ A.matchedRows)
    (f : X.tests.Test) : ∃ g : Y.tests.Test, ∀ᶠ b : A.N.rows Y.E in 𝓝 d,
      Y.tests.orbital b.val g = A.rows.row b f := by
  obtain ⟨g, hg⟩ := A.finite_matches matchingCovariance (fun _ : Unit => d) f
  have hl : IsLocallyConstant (fun p : Regular Y.φ => Y.tests.orbital p g) :=
    stableLocal Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g
  refine ⟨g, ?_⟩
  filter_upwards [A.near_matched_row var d hd f,
    continuous_subtype_val.continuousAt.eventually (hl.eventually_eq d.val)] with b hb h
  exact h.trans ((hg ()).trans hb.symm)

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

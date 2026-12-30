import Langlands.Endoscopy.SimultaneousTransfer.NormSourceChange
import Langlands.Endoscopy.SimultaneousTransfer.MatchedNeighborhood
import Langlands.Endoscopy.SimultaneousTransfer.ClassCutoff

/-! # Closedness of rational matching on the strong rows -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
open private RegularSlice.project_mem from Langlands.Endoscopy.SimultaneousTransfer.StableIntegrand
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
  {A : LocalMatching X Y} {δ : Regular Y.φ} {p : Regular X.α}

namespace NeutralMap
variable (f : A.NeutralMap δ p)

/-- Rows from which the projected point of `d` can be reached by the image of `f`. -/
def translationDomain (d : A.N.rows Y.E) : Set (A.N.rows Y.E) :=
  {c | ∃ a, (f.f a).val * Y.E.project c.val.val = Y.E.project d.val.val}

theorem near_translationDomain (hf : IsOpenMap f.f) (d : A.N.rows Y.E)
    (hd : RegularSlice.Same d.val δ) :
    ∀ᶠ z in 𝓝 d.val.val, ∀ c : A.N.rows Y.E, c.val.val = z → RegularSlice.Same d.val c.val →
      c ∈ f.translationDomain d := by
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp (hf _ isOpen_univ)
  have h1 : (1 : rationalPoints Y.H) ∈ U := by
    have h : (1 : neutralPoints (Y.S.projection δ).i) ∈ f.f '' Set.univ :=
      ⟨1, Set.mem_univ _, map_one f.f⟩
    rw [← he] at h
    exact h
  have hc : Continuous (fun z => Y.E.project d.val.val * (Y.E.project z)⁻¹) :=
    continuous_const.mul Y.E.continuous_project.inv
  have ht := hc.tendsto d.val.val
  rw [mul_inv_cancel] at ht
  filter_upwards [ht (hu.mem_nhds h1)] with z hz
  rintro c rfl hs
  have : IsAffineHom Y.J.X.hom := Y.E.upstairs.isConnectedReductive.isAffineHom
  have hm : d.val.val * c.val.val⁻¹ ∈ (rationalTwist Y.φ).centralizer δ.val := by
    rw [← hd.rational, hs.rational]
    exact hs.symm
  have hp := RegularSlice.project_mem (Y.S.projection δ) _ hm
  rw [map_mul, map_inv] at hp
  have hmem : (⟨_, hp⟩ : neutralPoints (Y.S.projection δ).i) ∈ f.f '' Set.univ := by
    rw [← he]
    exact hz
  obtain ⟨a, _, ha⟩ := hmem
  exact ⟨a, by rw [ha]; exact inv_mul_cancel_right _ _⟩

variable [CharZero F]

theorem matched_of_translation (hp : p.val ∈ A.N.locus Y.E δ) {c d : A.N.rows Y.E}
    (hs : RegularSlice.Same δ c.val) (hc : c ∈ A.matchedRows)
    (ht : c ∈ f.translationDomain d) : d ∈ A.matchedRows := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨r, hr⟩ := hc
  let q : Regular X.α := ⟨r, hr.2.1⟩
  obtain ⟨g, hg⟩ := A.open_neutralMap (p := q) hr
  have he := (Y.S.projection δ).le (RegularSlice.project_mem (Y.S.projection δ) _ hs)
  rw [map_mul, map_inv] at he
  obtain ⟨t, x, y, hx, hy⟩ := hp.2.2
  let D : A.N.MatchCoordinates (Y.E.project δ.val) p := ⟨t, x, y, hx, hy⟩
  obtain ⟨B, hB⟩ := D.withTarget (q := q) he hr.2.2
  have h := f.rational_sourceChange g hg hs D B hB.symm a
  obtain ⟨w, hw⟩ := D.shift B hB.symm (X.D.le p a.property) (f.graph a) h
  rw [ha] at hw
  exact ⟨w, d.property, NormData.model_of_strong_related d.property hw, hw⟩

end NeutralMap

variable [CharZero F] (A)

theorem near_unmatched (d : A.N.rows Y.E) (hd : d ∉ A.matchedRows) :
    ∀ᶠ c in 𝓝 d, c ∉ A.matchedRows := by
  apply A.near_of_slice d (· ∉ A.matchedRows)
  · intro b c he
    change ¬(A.N.locus Y.E b.val).Nonempty → ¬(A.N.locus Y.E c.val).Nonempty
    rw [A.A.locus_eq b.val c.val 1 (by rw [map_one, one_mul]; exact he)]
    exact id
  by_cases h : ∃ b ∈ A.matchedRows, RegularSlice.Same d.val b.val
  · obtain ⟨b, ⟨p, hp⟩, hb⟩ := h
    obtain ⟨f, hf⟩ := A.open_neutralMap (p := ⟨p, hp.2.1⟩) hp
    filter_upwards [f.near_translationDomain hf d hb] with z hz
    intro c he hs hc
    apply hd
    apply f.matched_of_translation hp _ hc (hz c he hs)
    have : IsAffineHom Y.J.X.hom := Y.E.upstairs.isConnectedReductive.isAffineHom
    unfold RegularSlice.Same
    rw [← hb.rational]
    let H := (rationalTwist Y.φ).centralizer d.val.val
    have ht := H.mul_mem hs (H.inv_mem hb)
    rwa [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at ht
  exact Eventually.of_forall (fun _ c _ hs hc => h ⟨c, hc, hs⟩)

theorem isClosed_matchedRows : IsClosed A.matchedRows :=
  isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun d hd => A.near_unmatched d hd)

theorem isClopen_matchedRows : IsClopen A.matchedRows :=
  ⟨A.isClosed_matchedRows, A.isOpen_matchedRows⟩

omit [CharZero F] in
theorem zero_unmatched (d : A.N.rows Y.E) (hd : d ∉ A.matchedRows) (f : X.tests.Test) :
    A.rows.row d f = 0 := A.row_zero d f fun _ hi => (hd ⟨_, hi⟩).elim

theorem locallyConstant_rows (var : A.SliceVariation) (f : X.tests.Test) :
    IsLocallyConstant (fun d : A.N.rows Y.E => A.rows.row d f) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro d
  by_cases hd : d ∈ A.matchedRows
  · exact A.near_matched_row var d hd f
  filter_upwards [A.near_unmatched d hd] with c hc
  exact (A.zero_unmatched c hc f).trans (A.zero_unmatched d hd f).symm

theorem matches_near_any (var : A.SliceVariation) (d : A.N.rows Y.E) (f : X.tests.Test) :
    ∃ g : Y.tests.Test, ∀ᶠ b : A.N.rows Y.E in 𝓝 d,
      Y.tests.orbital b.val g = A.rows.row b f := by
  by_cases hd : d ∈ A.matchedRows
  · exact A.matches_near var d hd f
  refine ⟨0, ?_⟩
  filter_upwards [A.near_unmatched d hd] with b hb
  rw [map_zero, A.zero_unmatched b hb]

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

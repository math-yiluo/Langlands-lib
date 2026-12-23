import Langlands.Endoscopy.TwistedAubert.JacquetExchange
import Langlands.Representation.Parabolic.QuotientCompactProof
import Langlands.Representation.Geometric.OrbitRestriction
import Langlands.Representation.Induction.CompactQuotientCutoff

/-! # Simultaneous support lifts for operators permuting double cosets -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open Geometric Induction
open scoped Classical
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {P Q : Subgroup G} {k : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {W : Type w} [AddCommGroup W] [Module ℂ W]

private theorem open_cutoff (hP : IsClosed (P : Set G)) {K U : Set (LeftQuotient P)}
    (hK : IsCompact K) (hU : IsOpen U) (h : K ⊆ U) :
    ∃ C : Set (LeftQuotient P), IsCompact C ∧ IsOpen C ∧ K ⊆ C ∧ C ⊆ U := by
  choose D hd ho hm hs using fun y : K =>
    exists_compactClopen_quotientNeighborhood P hP y U hU (h y.property)
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover D (fun y => (ho y).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hm ⟨y,hy⟩⟩)
  exact ⟨_,s.isCompact_biUnion (fun y _ => hd y),
    isOpen_biUnion (fun y _ => (ho y).isOpen),hs',Set.iUnion₂_subset (fun y _ => hs y)⟩

/-- The operator carries the nonzero set of every section to its image by
`θ`. The same map sends each cell to the indicated partner cell. -/
structure OrbitExchange (s : OrderedDoubleCosets P Q k) (σ : Representation ℂ P V)
    (e : W ≃ₗ[ℂ] SmoothFunctions P σ) (T : W → W) (θ : G ≃ₜ* G)
    (τ : Equiv.Perm (Fin k)) : Prop where
  cell : ∀ i g, quotientMap P g ∈ cosetOrbit P Q (s.representative i) →
    quotientMap P (θ g) ∈ cosetOrbit P Q (s.representative (τ i))
  zero : ∀ x g, eval P σ (e (T x)) (θ g) = 0 ↔ eval P σ (e x) g = 0

namespace OrbitExchange
variable {s : OrderedDoubleCosets P Q k} {σ : Representation ℂ P V}
    {e : W ≃ₗ[ℂ] SmoothFunctions P σ} {T : W → W} {θ : G ≃ₜ* G}
    {τ : Equiv.Perm (Fin k)} (H : OrbitExchange s σ e T θ τ)

/-- Membership in a support step, measured through the given induction model. -/
def Step (s : OrderedDoubleCosets P Q k) (σ : Representation ℂ P V)
    (e : W ≃ₗ[ℂ] SmoothFunctions P σ) (i : Fin (k+1)) (x : W) : Prop :=
  ∀ g, eval P σ (e x) g ≠ 0 → quotientMap P g ∈ s.initialOrbits i

include H

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem lower (i : Fin k) (x : W) (hx : Step s σ e i.succ x)
    (ht : Step s σ e (τ i).castSucc (T x)) : Step s σ e i.castSucc x := by
  intro g hg
  by_contra hn
  have h := H.cell i g (by rw [← s.initialOrbits_succ_diff]; exact ⟨hx g hg,hn⟩)
  rw [← s.initialOrbits_succ_diff] at h
  exact h.2 (ht _ (mt (H.zero x g).mp hg))

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
private theorem saturated (i : Fin (k+1)) (a b : G)
    (hab : quotientMap P a = quotientMap P b)
    (ha : quotientMap P (θ a) ∈ s.initialOrbits i) :
    quotientMap P (θ b) ∈ s.initialOrbits i := by
  obtain ⟨j,hj⟩ := s.covers (quotientMap P a)
  obtain ⟨l,hl,ha⟩ := ha
  have he : l = τ j := by
    by_contra hn
    exact Set.disjoint_left.mp (s.disjoint hn) ha (H.cell j a hj)
  exact ⟨τ j,he ▸ hl,H.cell j b (hab ▸ hj)⟩

/-- Cut out a compact open neighborhood of the part of the support in
cell `i`, small enough that its image lies in the partner's upper step. -/
theorem lift [CompactSpace (LeftQuotient P)] (hP : IsClosed (P : Set G))
    (i : Fin k) (x : W) (hx : Step s σ e i.succ x) :
    ∃ y, Step s σ e i.castSucc y ∧ Step s σ e (τ i).succ (T (x - y)) := by
  let K := quotientSupport P (eval P σ (e x)) \ s.initialOrbits i.castSucc
  have hK : IsCompact K := ((isClosed_quotientSupport P σ (e x)).inter
    (s.initial_open i.castSucc).isClosed_compl).isCompact
  let U := quotientMap P '' ((quotientMap P ∘ θ) ⁻¹' s.initialOrbits (τ i).succ)
  have hq := QuotientIntegration.leftQuotient_isOpenQuotientMap P
  have hU : IsOpen U := hq.isOpenMap _ ((s.initial_open _).preimage
    (hq.continuous.comp θ.continuous))
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨g,hg,rfl⟩,hn⟩
    have h := H.cell i g (by rw [← s.initialOrbits_succ_diff]; exact ⟨hx g hg,hn⟩)
    exact ⟨g,s.cosetOrbit_subset_initialOrbits_succ (τ i) h,rfl⟩
  obtain ⟨C,hc,ho,h1,h2⟩ := open_cutoff hP hK hU hKU
  let z := e.symm (smoothQuotientCutoff P σ C hc ho (e x))
  have hz (g : G) : eval P σ (e z) g = if quotientMap P g ∈ C then eval P σ (e x) g else 0 := by
    rw [show e z = _ from e.apply_symm_apply _,eval_smoothQuotientCutoff]
  refine ⟨x - z,?_,?_⟩
  · intro g hg
    rw [map_sub] at hg
    change eval P σ (e x) g - eval P σ (e z) g ≠ 0 at hg
    rw [hz] at hg
    by_contra hn
    by_cases h : eval P σ (e x) g = 0
    · exact hg (by simp [h])
    · have hm : quotientMap P g ∈ C := h1 ⟨⟨g,h,rfl⟩,hn⟩
      exact hg (by rw [ite_eq_left hm,sub_self])
  · rw [sub_sub_cancel]
    intro g hg
    obtain ⟨b,rfl⟩ := θ.surjective g
    have hb := mt (H.zero z b).mpr hg
    rw [hz] at hb
    have hm : quotientMap P b ∈ C := by by_contra hn; exact hb (ite_eq_right hn)
    obtain ⟨a,ha,hab⟩ := h2 hm
    exact H.saturated _ a b hab ha

end OrbitExchange
end Langlands.Endoscopy.TwistedAubert

namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric Aubert.ActualCutComplex
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n r : ℕ} {s : Cuts n} {Y : GLComplex.{u,v} D n}
    (L : Y.Columns) (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))
    {P : PairSizes n r} {σ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape σ P)

set_option maxHeartbeats 1200000 in
/-- Exchange of the actual supports of the induced sections gives exchange
on the Jacquet module, with the partner dictated by the column permutation. -/
theorem exchange_of_orbits (hs : reflect s = s) (hsq : Function.Involutive Y.T)
    (h : letI := D.topology
         letI := D.valuativeRel
         letI := D.localField
         OrbitExchange O.cells (L.shape.inducingRepresentation (D.leviHalfCharacter L.shape)
           L.source.representation) L.equiv.toLinearEquiv Y.T Y.θ (pairs.partner O.index hs)) :
    SupportExchange (L.support O) (Y.stableValue hs) (pairs.partner O.index hs) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearNonarchimedean n
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearT2Space n
  let : CompactSpace (Induction.LeftQuotient (L.shape.parabolic E.Carrier)) :=
    Parabolic.parabolicQuotientCompact E D L.shape
  exact L.exchange O hs (pairs.partner_twice O.index hs) hsq h.lower
    (h.lift (L.shape.isClosed_parabolic E.Carrier))

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns

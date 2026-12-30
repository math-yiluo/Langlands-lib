import Langlands.Endoscopy.TwistedAubert.SupportOverlap
import Langlands.Endoscopy.TwistedAubert.OrbitExchange
import Langlands.Endoscopy.TwistedAubert.ReversedColumns

/-! # Separating support cells on a coarser flag space -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.OrbitExchange
open Geometric Induction
open scoped Classical

universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] {P Q M : Subgroup G} {k : ℕ}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The transformed and original supports can be compared on `M \ G`
even if they cannot be compared pointwise on `P \ G`. -/
structure Coarse (M : Subgroup G) (σ : Representation ℂ P V)
    (e : W ≃ₗ[ℂ] SmoothFunctions P σ) (T : Module.End ℂ W) (θ : G ≃ₜ* G) : Prop where
  le : P ≤ M
  map : ∀ g ∈ P, θ g ∈ M
  vanishes : ∀ x g, (∀ a, quotientMap M (θ a) = quotientMap M g → eval P σ (e x) a = 0) →
    eval P σ (e (T x)) g = 0

namespace Coarse
variable {σ : Representation ℂ P V} {e : W ≃ₗ[ℂ] SmoothFunctions P σ}
    {T : Module.End ℂ W} {θ : G ≃ₜ* G} (D : Coarse M σ e T θ)

theorem separate (hM : IsClosed (M : Set G)) {K L : Set (LeftQuotient M)}
    (hK : IsCompact K) (hL : IsCompact L) (h : Disjoint K L) :
    ∃ C : Set (LeftQuotient M), IsClopen C ∧ K ⊆ C ∧ C ⊆ Lᶜ := by
  let := QuotientIntegration.leftQuotient_t2Space M hM
  choose U hu ho hm hs using fun y : K =>
    exists_compactClopen_quotientNeighborhood M hM y Lᶜ hL.isClosed.isOpen_compl
      (Set.disjoint_left.mp h y.property)
  obtain ⟨s,hs'⟩ := hK.elim_finite_subcover U (fun y => (ho y).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hm ⟨y,hy⟩⟩)
  exact ⟨_,⟨(s.isCompact_biUnion (fun y _ => hu y)).isClosed,
    isOpen_biUnion (fun y _ => (ho y).isOpen)⟩,hs',Set.iUnion₂_subset (fun y _ => hs y)⟩

private def project (φ : G →* G) (hφ : ∀ g ∈ P, φ g ∈ M) :
    LeftQuotient P → LeftQuotient M :=
  Quotient.map' φ (by
    intro a b hab
    apply QuotientGroup.rightRel_apply.mpr
    rw [← map_inv,← map_mul]
    exact hφ _ (QuotientGroup.rightRel_apply.mp hab))

omit [LocallyCompactSpace G] in
private theorem project_continuous (φ : G →* G) (hφ : ∀ g ∈ P, φ g ∈ M) (h : Continuous φ) :
    Continuous (project φ hφ) := by
  rw [← (QuotientIntegration.leftQuotient_isOpenQuotientMap P).continuous_comp_iff]
  exact (QuotientIntegration.leftQuotient_isOpenQuotientMap M).continuous.comp h

variable [CompactSpace (LeftQuotient P)]

omit [LocallyCompactSpace G] in
theorem cutoff (C : Set (LeftQuotient M)) (hc : IsClopen C) (x : W)
    (D : Coarse M σ e T θ) :
    ∃ z : W, (∀ a, eval P σ (e z) a = if quotientMap M (θ a) ∈ C then eval P σ (e x) a else 0) ∧
      ∀ g, eval P σ (e (T z)) g = if quotientMap M g ∈ C then eval P σ (e (T x)) g else 0 := by
  let A := project θ.toMonoidHom D.map ⁻¹' C
  have ha : IsClopen A := hc.preimage (project_continuous _ D.map θ.continuous)
  let z := e.symm (smoothQuotientCutoff P σ A ha.isClosed.isCompact ha.isOpen (e x))
  have hz (a : G) : eval P σ (e z) a =
      if quotientMap M (θ a) ∈ C then eval P σ (e x) a else 0 := by
    rw [show e z = _ from e.apply_symm_apply _,eval_smoothQuotientCutoff]
    rfl
  refine ⟨z,hz,fun g => ?_⟩
  split_ifs with hg
  · have he := D.vanishes (z-x) g (by
      intro a ha'
      rw [map_sub]
      change eval P σ (e z) a - eval P σ (e x) a = 0
      rw [hz,ha',ite_eq_left hg,sub_self])
    rw [map_sub,map_sub] at he
    exact sub_eq_zero.mp he
  · apply D.vanishes
    intro a ha'
    rw [hz,ha',ite_eq_right hg]

/-- If the two orbits are disjoint after projection, cut off a section on
the coarse space to retain its first grade and kill the second. -/
theorem split (D : Coarse M σ e T θ) (hM : IsClosed (M : Set G))
    (s : OrderedDoubleCosets P Q k) (i j : Fin k)
    (hne : ∀ a b, quotientMap P a ∈ cosetOrbit P Q (s.representative i) →
      quotientMap P b ∈ cosetOrbit P Q (s.representative j) →
      quotientMap M (θ a) ≠ quotientMap M b)
    (x : W) (hx : Step s σ e i.succ x) (ht : Step s σ e j.succ (T x)) :
    ∃ y, Step s σ e i.castSucc y ∧ Step s σ e j.castSucc (T (x-y)) := by
  let K (l : Fin k) (w : W) := quotientSupport P (eval P σ (e w)) \ s.initialOrbits l.castSucc
  have hk (l : Fin k) (w : W) : IsCompact (K l w) :=
    ((isClosed_quotientSupport P σ (e w)).inter (s.initial_open _).isClosed_compl).isCompact
  let p := project θ.toMonoidHom D.map
  let q := project (MonoidHom.id G) (P := P) (M := M) (fun _ hg => D.le hg)
  have hd : Disjoint (p '' K i x) (q '' K j (T x)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨a,ha,rfl⟩,ha'⟩,rfl⟩ ⟨_,⟨⟨b,hb,rfl⟩,hb'⟩,he⟩
    exact hne a b (by rw [← s.initialOrbits_succ_diff]; exact ⟨hx a ha,ha'⟩)
      (by rw [← s.initialOrbits_succ_diff]; exact ⟨ht b hb,hb'⟩) he.symm
  have hp : Continuous p := project_continuous _ D.map θ.continuous
  have hq : Continuous q := project_continuous _ (fun _ hg => D.le hg) continuous_id
  obtain ⟨C,hC,h1,h2⟩ := separate hM ((hk i x).image hp) ((hk j (T x)).image hq) hd
  obtain ⟨z,hz,htz⟩ := cutoff C hC x D
  refine ⟨x-z,?_,?_⟩
  · intro a ha
    rw [map_sub] at ha
    change eval P σ (e x) a - eval P σ (e z) a ≠ 0 at ha
    rw [hz] at ha
    by_contra hn
    by_cases he : eval P σ (e x) a = 0
    · exact ha (by simp [he])
    have hm : quotientMap M (θ a) ∈ C := h1 ⟨_,⟨⟨a,he,rfl⟩,hn⟩,rfl⟩
    exact ha (by rw [ite_eq_left hm,sub_self])
  · rw [sub_sub_cancel]
    intro b hb
    rw [htz] at hb
    split_ifs at hb with hm
    · by_contra hn
      exact h2 hm ⟨_,⟨⟨b,hb,rfl⟩,hn⟩,rfl⟩
    · exact (hb rfl).elim

end Coarse
end Langlands.Endoscopy.TwistedAubert.OrbitExchange

namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear Geometric Aubert.ActualCutComplex Induction
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n : ℕ} {s : Cuts n} {Y : GLComplex.{u,v} D n} (L : Y.Columns)
    (O : SupportOrder D L.shape (Aubert.ActualCutComplex.shape s))

theorem value_translate (x : Y.A) (a g : GeneralLinear n E.Carrier) :
    L.value (action D Y.A g x) a = L.value x (a * g) := by
  let := D.topology
  rw [← L.value_action, ← Module.End.mul_apply, ← map_mul, L.value_action]

set_option maxHeartbeats 1400000 in
theorem coarse_of_kernel (M : Subgroup (GeneralLinear n E.Carrier))
    (hle : L.shape.parabolic E.Carrier ≤ M) (hθ : ∀ g ∈ M, Y.θ g ∈ M)
    (hk : letI := D.topology; ∀ x, (∀ a ∈ M, L.value x a = 0) → L.value (Y.T x) 1 = 0) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    OrbitExchange.Coarse M (L.shape.inducingRepresentation
      (D.leviHalfCharacter L.shape) L.source.representation)
      L.equiv.toLinearEquiv Y.T.toLinearMap Y.θ := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  refine ⟨hle, fun g hg => hθ g (hle hg), ?_⟩
  intro x g hx
  change L.value (Y.T x) g = 0
  have he : Y.θ (Y.θ.symm g) = g := Y.θ.apply_symm_apply g
  rw [← L.value_action, ← he, ← Y.ht]
  apply hk
  intro a ha
  rw [L.value_translate]
  apply hx
  rw [map_mul,he]
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact M.inv_mem (hθ a ha)))

set_option maxHeartbeats 1400000 in
/-- A kernel condition over the identity coset suffices to separate any two
fine cells whose projections to the larger quotient are disjoint after twisting. -/
theorem overlap_of_coarse (hs : reflect s = s) (hsq : Function.Involutive Y.T)
    (i j : Fin O.length) (M : Subgroup (GeneralLinear n E.Carrier))
    (hM : letI := D.topology; IsClosed (M : Set (GeneralLinear n E.Carrier)))
    (hle : L.shape.parabolic E.Carrier ≤ M) (hθ : ∀ g ∈ M, Y.θ g ∈ M)
    (hk : letI := D.topology; ∀ x, (∀ a ∈ M, L.value x a = 0) → L.value (Y.T x) 1 = 0)
    (hne : letI := D.topology
           letI := D.valuativeRel
           letI := D.localField
           ∀ a b, quotientMap _ a ∈ cosetOrbit (L.shape.parabolic E.Carrier)
               ((Aubert.ActualCutComplex.shape s).parabolic E.Carrier) (O.cells.representative i) →
             quotientMap _ b ∈ cosetOrbit (L.shape.parabolic E.Carrier)
               ((Aubert.ActualCutComplex.shape s).parabolic E.Carrier) (O.cells.representative j) →
             quotientMap M (Y.θ a) ≠ quotientMap M b) :
    SupportExchange.VanishingOverlap (L.support O) (Y.stableValue hs) i j := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearNonarchimedean n
  let := D.generalLinearLocallyCompactSpace n
  let := D.generalLinearT2Space n
  let : CompactSpace (Induction.LeftQuotient (L.shape.parabolic E.Carrier)) :=
    Parabolic.parabolicQuotientCompact E D L.shape
  have h := L.coarse_of_kernel M hle hθ hk
  exact L.overlap_of_sections O hs hsq i j (h.split hM O.cells i j hne)

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns

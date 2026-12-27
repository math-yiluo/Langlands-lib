import Langlands.Endoscopy.SimultaneousTransfer.TransitionAction
import Langlands.Endoscopy.SimultaneousTransfer.LocalDiagram
import Langlands.Endoscopy.SimultaneousTransfer.LeviNormDet
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum

/-! # Compatible transitions for a family of local norm charts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}

namespace LocalMatching

/-- Transitions for a single relevant datum. One pair suffices for the action on all tests. -/
structure Automorphisms (A : LocalMatching X Y) where
  R : Type v
  [group : Group R]
  action : TransitionAction R A
  matched : Nonempty (A.N.Pairs Y.E)

attribute [instance] Automorphisms.group

def Automorphisms.symmetries {A : LocalMatching X Y} (D : A.Automorphisms) : Symmetries Y :=
  D.action.symmetries D.matched

open LeviMatching in
/-- Norm charts, root and cycle restrictions and one common normalization for one embedding. -/
structure LeviComparison (L : SourceLevi X M) (W : TargetLevi Y V)
    (A : LocalMatching X Y) (a : LocalMatching M V) : Prop where
  align : MW.LeviNorm.Aligned L.L.normInclusion W.W.down.normInclusion a.N.chart A.N.chart
  desc : MW.LeviNorm.Descends a.N.chart
  roots : ∀ p q, ExtendsPair L.L W.W (n := a.N) (N := A.N) p q →
    Bifactor.RootRestriction (a.A.relative.roots p) (A.A.relative.roots q)
  cycles : ∀ p q, ExtendsPair L.L W.W (n := a.N) (N := A.N) p q →
    ∀ r s, ExtendsPair L.L W.W (n := a.N) (N := A.N) r s →
      Bifactor.PairingRestriction (a.A.relative.cycles p r) (A.A.relative.cycles q s)
  anchor : (∃ p q, ExtendsPair L.L W.W (n := a.N) (N := A.N) p q) →
    ∃ p q, ExtendsPair L.L W.W (n := a.N) (N := A.N) p q ∧ a.A.Δ p = A.A.Δ q

/-- Exclusion of rational correspondences on a downstairs semisimple Levi locus. -/
def Excluded (A : LocalMatching X Y) (W : TargetLevi Y V) : Prop :=
  ∀ δ, TwistedSemisimple V.θ δ → ∀ p, ¬ MW.LeviNorm.D A.N.chart (W.W.down.chart.j δ) p

omit [CharZero F] in
/-- Any member of the auxiliary matching locus gives a rational MW pair. -/
theorem correspondence (A : LocalMatching X Y) {δ : Regular Y.φ} {p : rationalPoints X.G}
    (hp : p ∈ A.N.locus Y.E δ) : MW.LeviNorm.D A.N.chart (Y.E.project δ.val) p := by
  obtain ⟨m⟩ := hp.2.1
  refine ⟨hp.2.2, m.semisimple, ?_⟩
  obtain ⟨t⟩ := m.geometric
  exact ⟨⟨fun x y => Subtype.ext (t.commute x.property y.property)⟩⟩

omit [CharZero F] in
theorem Excluded.empty {A : LocalMatching X Y} {W : TargetLevi Y V} (h : A.Excluded W)
    (q : W.W.up.regular) : A.N.locus Y.E (W.W.up.ambient q) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  have hc := A.correspondence hp
  change MW.LeviNorm.D A.N.chart (Y.E.project (W.W.up.chart.j q.val.val)) p at hc
  rw [W.W.project] at hc
  exact h _ (twistedSemisimple_project V.E _ q.val.property.some.semisimple) p hc

end LocalMatching

namespace LocalFamily
variable (Z : LocalFamily.{u,w} F)

/-- The group for a proper label is chosen once, independently of the occurrence.
Different embeddings can have different chart comparisons. -/
structure Transitions where
  top : ∀ e, (Z.main e).Automorphisms.{u,v}
  fixed : ∀ e g, (top e).action.source g = ChartIso.refl Z.X.α ∧ (top e).action.scalar g = 1
  lower : ∀ p i (hi : Z.label i = some p), (Z.lower p i hi).Automorphisms.{u,v}
  lifts : ∀ p i hi g, ∃ n : (Z.sourceLevi p).rationalNormalizer,
    (lower p i hi).action.source g = (Z.sourceLevi p).normalizerIso n ∧
    (lower p i hi).action.scalar g = (Z.X.D.ω n.val)⁻¹

/-- Conditions on occurrences, separate from the action on a shared label. -/
structure Comparisons : Prop where
  relevant : ∀ e r p (h : Z.label (Z.pair e r) = some p),
    LocalMatching.LeviComparison (Z.sourceLevi p) (Z.targetLevi e r) (Z.main e) (Z.lower p _ h)
  other : ∀ e r, (Z.main e).Excluded (Z.other e r)

namespace Transitions
variable {Z} (D : Z.Transitions.{u,v,w})

private theorem exists_at (i : Z.Plus) : ∃ S : Symmetries (Z.Y i),
    (∀ e, Z.top e = i → HEq S (D.top e).symmetries) ∧
    ∀ p (h : Z.label i = some p), S = (D.lower p i h).symmetries := by
  have split : Z.label i = none ∨ ∃ p, Z.label i = some p := by
    cases Z.label i <;> simp
  rcases split with hi | ⟨p, hi⟩
  · obtain ⟨e, rfl⟩ := (Z.top_iff i).mp hi
    refine ⟨(D.top e).symmetries, ?_, ?_⟩
    · intro f hf
      obtain rfl := Z.top.injective hf
      rfl
    · intro p hp
      exact False.elim (by rw [hi] at hp; contradiction)
  · refine ⟨(D.lower p i hi).symmetries, ?_, ?_⟩
    · intro e he
      have h := (Z.top_iff i).mpr ⟨e, he⟩
      rw [hi] at h
      contradiction
    · intro q hq
      obtain rfl := Option.some.inj (hi.symm.trans hq)
      rfl

/-- Assemble the actions using the disjoint top and proper labels. -/
def sym (i : Z.Plus) : Symmetries (Z.Y i) := (D.exists_at i).choose

theorem sym_top (e : Z.Ell) : D.sym (Z.top e) = (D.top e).symmetries :=
  eq_of_heq ((D.exists_at (Z.top e)).choose_spec.1 e rfl)

theorem sym_lower (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p) :
    D.sym i = (D.lower p i hi).symmetries := (D.exists_at i).choose_spec.2 p hi

/-- Keep all the data and occurrences and install the constructed groups. -/
def family : LocalFamily.{u,w} F := { Z with sym := D.sym }

/-- Choose a single rational normalizer for a given symmetry before specifying
the ambient matching or the embedding of this Levi. -/
theorem common_normalizer (p : Z.Proper) (i : Z.Plus) (hi : Z.label i = some p)
    (c : Symmetry (Z.Y i)) (hc : c ∈ (D.sym i).members) :
    ∃ n : (Z.sourceLevi p).rationalNormalizer,
      ∀ {Y₀ : StableSpace F} (A : LocalMatching Z.X Y₀) (W : TargetLevi Y₀ (Z.Y i)),
        LeviMatching.Forward (Z.sourceLevi p).L W.W.down A.N (Z.lower p i hi).N →
          LeviMatching.PairAction (N := A.N) (D := Z.X.D) (Z.sourceLevi p).L W.W
            (Z.lower p i hi).A c.C c.I n.val ((Z.sourceLevi p).normalizerIso n).mapEquiv := by
  rw [D.sym_lower p i hi] at hc
  obtain ⟨g, rfl⟩ := hc
  obtain ⟨n, hs, ht⟩ := D.lifts p i hi g
  exact ⟨n, fun A W f => (D.lower p i hi).action.pairAction (A₀ := A) (W := W) f hs ht⟩

theorem compatible (C : Z.Comparisons) (compare : Bifactor.LeviBifactorStatement.{u,u,u}) :
    D.family.Compatible where
  top := by
    intro e c hc
    change c ∈ (D.sym (Z.top e)).members at hc
    rw [D.sym_top] at hc
    obtain ⟨g, rfl⟩ := hc
    exact (D.top e).action.normalization (D.fixed e g).1 (D.fixed e g).2
  relevant := by
    intro e r p h
    have b := C.relevant e r p h
    exact LeviMatching.compatible_of_aligned b.align b.desc compare b.roots b.cycles b.anchor
  action := by
    intro e r p h c hc
    obtain ⟨n, hn⟩ := D.common_normalizer p _ h c hc
    have b := C.relevant e r p h
    have f := (LeviMatching.forward_of_aligned MW.leviNorm b.align b.desc).1
    exact ⟨_, _, hn (Z.main e) (Z.targetLevi e r) f⟩
  irrelevant := fun e r q _ => (C.other e r).empty q

/-- For already specified symmetry groups it suffices to cover their members. -/
theorem compatible_of_subset (C : Z.Comparisons) (compare : Bifactor.LeviBifactorStatement.{u,u,u})
    (h : ∀ i, (Z.sym i).members ⊆ (D.sym i).members) : Z.Compatible := by
  have H := D.compatible C compare
  exact ⟨fun e c hc => H.top e c (h _ hc), H.relevant,
    fun e r p hi c hc => H.action e r p hi c (h _ hc), H.irrelevant⟩

end Transitions
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer

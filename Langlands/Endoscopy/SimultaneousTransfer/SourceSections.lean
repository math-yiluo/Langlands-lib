import Langlands.Endoscopy.SimultaneousTransfer.SourceNeighborhood
import Langlands.Endoscopy.SimultaneousTransfer.FiniteRows
import Langlands.Endoscopy.SimultaneousTransfer.FullTrack
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex

noncomputable section
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w z
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Z : LocalFamily.{u,w} F}
  {T : Type z} [TopologicalSpace T] {t : T}

/-- Vanishing of a neutral orbital integral propagates on a full track.
No local constancy of the component index is necessary. -/
theorem SourceSpace.zero_near [LocallyCompactSpace T] (q : T → Regular X.α)
    (B : X.D.FullTrack q t) (x : X.tests.Q) (h : X.tests.eval (q t) x = 0) :
    ∀ᶠ s in 𝓝 t, X.tests.eval (q s) x = 0 := by
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  change SchwartzBruhat (rationalPoints X.G) at f
  change X.D.normalized X.d (q t) f = 0 at h
  filter_upwards [B.constant f] with s hs
  have hn : 0 < X.D.index (q s) := by
    let Q := LeftQuotient ((neutralPoints (X.D.model (q s)).i).subgroupOf
      ((rationalTwist X.α).centralizer (q s).val))
    have : Finite Q := (X.D.components (q s)).finite
    have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
    exact Nat.card_pos
  have nz : (X.D.index (q s) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← X.D.inv_index_mul_normalized centralizerIndex X.d, ← X.D.inv_index_mul_normalized
    centralizerIndex X.d (q t), h, mul_zero] at hs
  exact (mul_eq_zero.mp hs).resolve_left (inv_ne_zero nz)

namespace LocalFamily.Grading
variable (A : Z.Grading) (C : OrbitParameter Z.X.α T) (p : Z.Proper)

/-- Consistency of the prescribed values on each ambient rational orbit. -/
def Covariant : Prop := ∀ a : A.cusp p, ∀ i j g,
  (rationalTwist Z.X.α).conj g (A.point p i).val = (A.point p j).val →
  A.prescribed p a j = ((Z.X.D.ω g)⁻¹ : ℂˣ).val * A.prescribed p a i

/-- A family of common regular rows with the full quotient measures and
proper orbit map on its Levi. -/
inductive Track (t : T) where
  | chosen (q : T → (Z.sourceLevi p).L.regular)
      (B : (Z.M p).D.FullTrack (fun s => (q s).val) t)
  | other (r : A.off p) (q : T → (Z.sourceLevi r.val).L.regular)
      (B : (Z.M r.val).D.FullTrack (fun s => (q s).val) t)

variable {A p}

def Track.row (B : A.Track p t) (s : T) : A.SourceIndex p :=
  match B with
  | .chosen q _ => .inl (q s)
  | .other r q _ => .inr ⟨r, q s⟩

variable [CharZero F] [LocallyCompactSpace T]

theorem Track.agree (B : A.Track p t) (d : DescentLaws.{u}) (a : A.cusp p) (x : Z.X.tests.Q)
    (h : Z.X.tests.eval (A.point p (B.row t)) x = A.prescribed p a (B.row t)) :
    ∀ᶠ s in 𝓝 t, Z.X.tests.eval (A.point p (B.row s)) x = A.prescribed p a (B.row s) := by
  cases B with
  | chosen q B =>
    have hz := SourceSpace.zero_near (X := Z.M p) _ B ((Z.sourceLevi p).constant d x - a.val)
      (by rw [map_sub, (Z.sourceLevi p).eval, sub_eq_zero]; exact h)
    filter_upwards [hz] with s hs
    rw [map_sub, (Z.sourceLevi p).eval, sub_eq_zero] at hs
    exact hs
  | other r q B =>
    have hz := SourceSpace.zero_near (X := Z.M r.val) _ B ((Z.sourceLevi r.val).constant d x)
      (by rw [(Z.sourceLevi r.val).eval]; exact h)
    filter_upwards [hz] with s hs
    rw [(Z.sourceLevi r.val).eval] at hs
    exact hs

variable (A p)

/-- Locally, a finite set of tracks suffices up to ambient rational conjugacy. -/
structure Sections (t : T) where
  I : Type w
  [finite : Finite I]
  line : I → A.Track p t
  cover : ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s →
    ∃ i g, (rationalTwist Z.X.α).conj g (A.point p ((line i).row s)).val = (A.point p j).val

attribute [instance] Sections.finite

variable {A C p}

theorem Sections.lift (S : A.Sections C p t) (R : RowLaws.{u}) (coh : Z.X.D.Coherent)
    (cov : A.Covariant p) (a : A.cusp p) :
    ∃ x : Z.X.tests.Q, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s →
      Z.X.tests.eval (A.point p j) x = A.prescribed p a j := by
  let i (k : S.I) := (S.line k).row t
  obtain ⟨x, hx⟩ := Z.X.interpolate coh (fun k => A.point p (i k))
    (fun k => A.prescribed p a (i k)) (fun k l => cov a (i k) (i l))
  refine ⟨x, ?_⟩
  filter_upwards [S.cover, eventually_all.mpr (fun k =>
    (S.line k).agree R.toDescentLaws a x (hx k))] with s hs he
  intro j hj
  obtain ⟨k, g, hg⟩ := hs j hj
  rw [Source.eval_conj coh Z.X.d R.conjugacy orbitalCharacter _ _ g hg, he k, cov a _ _ g hg]

variable (A C)

/-- Use centralizer descent only where regular sections or vanishing do
not already apply. -/
def SourcePatches : Prop := ∀ p ∈ A.reps, ∀ t : T,
  (∀ a : A.cusp p, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s → A.prescribed p a j = 0) ∨
    Nonempty (A.SourceNeighborhood C p t) ∨ (A.Covariant p ∧ Nonempty (A.Sections C p t))

omit [CharZero F] [LocallyCompactSpace T] in
theorem patches_of_descent (h : A.SourceDescent C) : A.SourcePatches C := by
  intro p hp t
  exact (h p hp t).imp_right Or.inl

theorem germs_of_patches (R : RowLaws.{u}) (coh : Z.X.D.Coherent) (h : A.SourcePatches C) :
    A.SourceGerms C := by
  intro p hp a t
  have ex : ∃ x : Z.X.tests.Q, ∀ᶠ s in 𝓝 t, ∀ j, C.value (A.point p j).val = s →
      Z.X.tests.eval (A.point p j) x = A.prescribed p a j := by
    rcases h p hp t with zero | central | regular
    · exact ⟨0, (zero a).mono fun s hs j hj => (map_zero _).trans (hs j hj).symm⟩
    · exact central.some.lift a
    · exact regular.2.some.lift R coh regular.1 a
  obtain ⟨x, hx⟩ := ex
  obtain ⟨V, hV, ho, ht⟩ := mem_nhds_iff.mp hx
  refine ⟨V, ht, ho, x, fun q hq => ?_, fun r hr q hq => ?_⟩
  · exact hV hq (.inl q) rfl
  · exact hV hq (.inr ⟨⟨r, hr⟩, q⟩) rfl

end LocalFamily.Grading
end Langlands.Endoscopy.SimultaneousTransfer

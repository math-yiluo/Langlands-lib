import Langlands.Endoscopy.SimultaneousTransfer.NormalizerTransition
import Langlands.Endoscopy.SimultaneousTransfer.CycleTransfer
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent

/-! # From normalizer transporters to the Levi row comparison -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w v' z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

namespace SourceLevi
variable {X M B : SourceSpace F} {Y V : StableSpace F} (L : SourceLevi X M)
  (h : M = B) (n : L.rationalNormalizer) (A : LocalMatching B Y) (a : LocalMatching M V)
  (P : Symmetries Y) (E : a.Automorphisms.{u,v}) (lifts : E.Lifts L)

/-- A simultaneous chart comparison and lifts of individual symmetries,
allowing the same source to be listed separately in the two diagrams. -/
structure Transporter where
  compare : L.ChartComparison n (h.symm ▸ A) a
  old : LocalMatching.Automorphisms.{u,v'} (X := M) (Y := Y) (h.symm ▸ A)
  members : old.symmetries = P
  squares : ∀ g, ∃ k, compare.Square old E lifts g k

namespace Transporter
variable {L h n A a P E lifts} (T : Transporter.{u,v,v'} L h n A a P E lifts)

theorem respects : T.compare.change.Respects P E.symmetries := by
  have ht := T.compare.respects T.old E lifts T.squares
  rw [T.members] at ht
  exact ht

theorem identify (laws : RowLaws.{u}) (coh : X.D.Coherent) :
    A.rows.Identification a.rows ((SourceSpace.relabel h).symm.trans
      (L.weylAction coh (QuotientGroup.mk n))) (T.compare.change.equiv laws.toDescentLaws) := by
  cases h
  exact T.compare.rows.identify laws coh

end Transporter
end SourceLevi

namespace LocalFamily.Transitions
variable {Z : LocalFamily.{u,w} F} (D : Z.Transitions.{u,v,w}) (p : Z.Proper)
  (M : LocalFamily.{u,w} F) (A : D.family.LeviTowers)

/-- A representative of each pair label, with disjoint orbits. Each
elliptic label can be taken to such a representative by a rational
normalizer with compatible comparison data. -/
structure EllipticTransport where
  same : Z.M p = M.X
  cover : M.X.LeviCover M.M M.sourceLevi
  complete : ∀ i : Z.pairFiber p, (Z.Y i.val).Covers (A.target i.val) (A.stable i.val)
  relevant : ∀ e r, (M.targetLevi e r).W.down.IsProper
  irrelevant : ∀ e r, (M.other e r).W.down.IsProper
  act : (Z.sourceLevi p).Weyl →* Equiv.Perm M.Ell
  base : Z.pairFiber p → M.Ell
  separate : ∀ i j w, act w (base i) = base j → i = j
  lift : ∀ (i : Z.pairFiber p) w, act w (base i) = base i →
    ∃ (g : (D.lower p i.val i.property).R) (n : (Z.sourceLevi p).rationalNormalizer),
      (D.lower p i.val i.property).action.source g = (Z.sourceLevi p).normalizerIso n ∧
      QuotientGroup.mk n = w
  transport : ∀ e : M.Ell, ∃ (i : Z.pairFiber p) (n : (Z.sourceLevi p).rationalNormalizer),
    act (QuotientGroup.mk n) e = base i ∧
    Nonempty (SourceLevi.Transporter.{u,v,v'} (Z.sourceLevi p) same n (M.main e)
      (Z.lower p i.val i.property) (M.sym (M.top e)) (D.lower p i.val i.property)
      (D.lifts p i.val i.property))

namespace EllipticTransport
variable {D p M A} (T : EllipticTransport.{u,v,w,v'} D p M A)

def label (e : M.Ell) : Z.pairFiber p := (T.transport e).choose

def representative (e : M.Ell) : (Z.sourceLevi p).rationalNormalizer :=
  (T.transport e).choose_spec.choose

theorem move (e : M.Ell) : T.act (QuotientGroup.mk (T.representative e)) e = T.base (T.label e) :=
  (T.transport e).choose_spec.choose_spec.1

def transporter (e : M.Ell) : SourceLevi.Transporter.{u,v,v'} (Z.sourceLevi p) T.same
    (T.representative e) (M.main e) (Z.lower p (T.label e).val (T.label e).property)
    (M.sym (M.top e)) (D.lower p (T.label e).val (T.label e).property)
    (D.lifts p (T.label e).val (T.label e).property) :=
  (T.transport e).choose_spec.choose_spec.2.some

theorem label_eq (e : M.Ell) (i : Z.pairFiber p) {w : (Z.sourceLevi p).Weyl}
    (hw : T.act w e = T.base i) : T.label e = i := by
  apply T.separate _ _ (w * (QuotientGroup.mk (T.representative e))⁻¹)
  rw [← T.move, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hw]

def orbits : D.EllipticOrbits p M where
  act := T.act
  orbit := T.label
  base := T.base
  section_eq i := T.label_eq _ i (w := 1) (by rw [map_one]; rfl)
  constant w e := T.label_eq _ _ (w := QuotientGroup.mk (T.representative e) * w⁻¹) (by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, T.move])
  rep e := QuotientGroup.mk (T.representative e)
  move := T.move
  lift := T.lift

/-- The matching and fixed-space comparisons follow from the same
normalized transitions for the chosen transporters. -/
def charts (laws : RowLaws.{u}) (coh : Z.X.D.Coherent) : D.LeviChartRows p M laws coh A where
  same := T.same
  cover := T.cover
  orbits := T.orbits
  change e := (T.transporter e).compare.change
  complete := T.complete
  relevant := T.relevant
  irrelevant := T.irrelevant
  respects e := by
    rw [D.sym_lower p _ (T.orbits.orbit e).property]
    exact (T.transporter e).respects
  identify e := (T.transporter e).identify laws coh

end EllipticTransport

local notation "d" => normDensity.laws.toDescentLaws

/-- Assemble the graded row comparisons from transporters while keeping
the analytic patches and the two tower chart conditions explicit. -/
def cyclesOfTransport (B : D.family.CyclePatches.{u,w,z}) (src : A.SourceCharts)
    (tgt : A.TargetCharts) (ext : A.PatchesAtElliptic B.coherent d B.patches.data.parameter)
    (levi : ∀ p ∈ A.reps, ∃ M : LocalFamily.{u,w} F, Nonempty (M.CyclePatches.{u,w,z}) ∧
      Nonempty (EllipticTransport.{u,v,w,v'} D p M A)) : D.family.CycleTransfer.{u,w,z} where
  ambient := B
  tower := A
  source := src
  target := tgt
  extension := ext
  levi := by
    intro p hp
    obtain ⟨M, ⟨C⟩, ⟨T⟩⟩ := levi p hp
    exact ⟨M, ⟨C⟩, ⟨((T.charts normDensity.laws B.coherent).cosets
      leviSemisimpleDescent src hp C.coherent).rows B.compat⟩⟩

end LocalFamily.Transitions
end Langlands.Endoscopy.SimultaneousTransfer

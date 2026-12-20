import Langlands.Endoscopy.CoTempered.MixedTransition
import Langlands.Endoscopy.TwistedAubert.GLMaps
import Langlands.Endoscopy.TwistedAubert.GLTerminal
import Langlands.Endoscopy.TwistedAubert.TerminalSequence

/-! # The extension on the Aubert side of the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy
open CoTempered TwistedAubert
universe u v a b c
set_option maxHeartbeats 1200000

namespace CoTempered.MixedTransition
variable {G : Type u} [Group G]
    {U : Type a} [AddCommGroup U] [Module ℂ U] {δ : Representation ℂ G U}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {I : Representation ℂ G V}
    {W : Type c} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W}

/-- The endomorphism condition on the middle representation in AGIKMS 4.5.2. -/
def ScalarEnd (I : Representation ℂ G V) : Prop :=
  ∀ f : I.IntertwiningMap I, ∃ c : ℂ, f = c • Representation.IntertwiningMap.id I

/-- A splitting would give a scalar projection, zero on the quotient and the
identity on a nonzero subrepresentation. -/
def extensionOfScalarEnd (j : δ.IntertwiningMap I) (q : I.IntertwiningMap π)
    (h : Function.Injective j ∧ j.toLinearMap.range = q.toLinearMap.ker ∧ Function.Surjective q)
    (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hI : ScalarEnd I) : Extension δ I π where
  j := j
  q := q
  inj := h.1
  surj := h.2.2
  exactness := h.2.1
  nonsplit := by
    rintro ⟨t,ht⟩
    let := hδ
    let := hπ
    let : Nontrivial U := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) δ.asModule
    let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) π.asModule
    obtain ⟨c,hc⟩ := hI (j.comp t)
    have e (y : V) : j (t y) = c • y := congrArg (fun f : I.IntertwiningMap I => f y) hc
    obtain ⟨w,hw⟩ := exists_ne (0 : W)
    obtain ⟨y,rfl⟩ := h.2.2 w
    have hk : q (j (t y)) = 0 := by
      change j (t y) ∈ q.toLinearMap.ker
      rw [← h.2.1]
      exact ⟨t y,rfl⟩
    rw [e,map_smul] at hk
    have hc0 := (smul_eq_zero.mp hk).resolve_right hw
    obtain ⟨x,hx⟩ := exists_ne (0 : U)
    apply hx
    apply h.1
    rw [map_zero, ← ht x, e, hc0, zero_smul]
end CoTempered.MixedTransition

namespace TwistedAubert.TraceDiagram.ChainMap
variable {G : Type u} [Group G] [TopologicalSpace G] {X Y Z : TraceDiagram.{u,v} G}
    {i : ChainMap X Y} {q : ChainMap Y Z} {m : ℕ}

/-- Exactness below the common terminal degree follows from the two ends as
soon as the middle differential squares to zero. -/
theorem Exact.middle (h : Exact i q) (hx : X.ExactBelow m) (hz : Z.ExactBelow m)
    (sq : ∀ k v, Y.d (k+1) (Y.d k v) = 0) : Y.ExactBelow m := by
  intro k hk
  apply le_antisymm
  · cases k with
    | zero => exact bot_le
    | succ k =>
      rintro _ ⟨v,rfl⟩
      exact sq k v
  intro y hy
  change Y.d k y = 0 at hy
  have hb : q.map k y ∈ Z.boundary k := by
    rw [hz k hk]
    change Z.d k (q.map k y) = 0
    rw [← q.comm,hy,map_zero]
  obtain ⟨y',hy',he⟩ := q.boundary_onto h.surj k hb
  have hy'0 : Y.d k y' = 0 := by
    cases k with
    | zero => rw [show y' = 0 from hy',map_zero]
    | succ k =>
      obtain ⟨v,rfl⟩ := hy'
      exact sq k v
  obtain ⟨x,hx'⟩ := h.lift k (y - y') (by rw [map_sub, he, sub_self])
  have hx0 : x ∈ X.boundary k := by
    rw [hx k hk]
    change X.d k x = 0
    apply h.inj (k+1)
    rw [i.comm, hx', map_sub, hy, hy'0, sub_zero, map_zero]
  have hm := i.boundary_map k hx0
  rw [hx'] at hm
  simpa using (Y.boundary k).add_mem hm hy'
end TwistedAubert.TraceDiagram.ChainMap

namespace TwistedAubert.GLComplex
open CoTempered.MixedTransition Aubert.ActualCutComplex
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n : ℕ}
    {X Y Z : GLComplex.{u,v} D n}

/-- A short exact sequence of inputs to the GL cut complex with compatible twists. -/
structure Sequence (X Y Z : GLComplex.{u,v} D n) where
  i : (action D X.A).IntertwiningMap (action D Y.A)
  q : (action D Y.A).IntertwiningMap (action D Z.A)
  inj : Function.Injective i
  ker : i.toLinearMap.range = q.toLinearMap.ker
  surj : Function.Surjective q
  left : X.θ = Y.θ
  right : Y.θ = Z.θ
  sub : ∀ x, i (X.T x) = Y.T (i x)
  quot : ∀ y, q (Y.T y) = Z.T (q y)

/-- The natural chain map in the actual GL complex. -/
def chainMap (X Y : GLComplex.{u,v} D n) (f : (action D X.A).IntertwiningMap (action D Y.A)) :
    letI := D.topology
    TraceDiagram.ChainMap X.traceDiagram Y.traceDiagram :=
  letI := D.topology
  ⟨X.degreeMap Y f, X.degreeMap_d Y f⟩

namespace Sequence
variable (s : Sequence X Y Z)

theorem exact : letI := D.topology
    TraceDiagram.ChainMap.Exact (X.chainMap Y s.i) (Y.chainMap Z s.q) := by
  let := D.topology
  have he := X.degreeMap_exact Y Z s.i s.q s.inj s.surj s.ker
  exact ⟨fun k => (he k).1, fun k => (he k).2.1, fun k => (he k).2.2⟩

include s in
theorem middle {m : ℕ} : letI := D.topology
    X.traceDiagram.ExactBelow m → Z.traceDiagram.ExactBelow m →
    Y.traceDiagram.Resolves m (Y.projection m) := by
  let := D.topology
  intro hx hz
  apply Y.resolves_of_exactBelow m
  exact s.exact.middle hx hz (fun k v => (diagram D (action D Y.A)).degreeDifferential_square k v)

variable {U : Type a} [AddCommGroup U] [Module ℂ U] {δ : Representation ℂ (GeneralLinear n E.Carrier) U}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {I : Representation ℂ (GeneralLinear n E.Carrier) V}
    {W : Type c} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear n E.Carrier) W}
    {m : ℕ} {pX : letI := D.topology; (X.traceDiagram.ρ m).IntertwiningMap δ}
    {pY : letI := D.topology; (Y.traceDiagram.ρ m).IntertwiningMap I}
    {pZ : letI := D.topology; (Z.traceDiagram.ρ m).IntertwiningMap π}

/-- The two induced maps on specified terminal realizations, with nonsplitting
from the scalar endomorphism condition on the middle term. -/
def extension (s : Sequence X Y Z) (hx : letI := D.topology; X.traceDiagram.Resolves m pX)
    (hy : letI := D.topology; Y.traceDiagram.Resolves m pY)
    (hz : letI := D.topology; Z.traceDiagram.Resolves m pZ)
    (hδ : δ.IsIrreducible) (hπ : π.IsIrreducible) (hI : ScalarEnd I) : Extension δ I π :=
  letI := D.topology
  extensionOfScalarEnd _ _ (s.exact.induced hx hy hz) hδ hπ hI

end Sequence
end TwistedAubert.GLComplex
end Langlands.Endoscopy

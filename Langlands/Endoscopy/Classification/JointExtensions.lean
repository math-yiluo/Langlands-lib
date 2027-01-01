import Langlands.Endoscopy.Classification.CopyExtensions
import Langlands.Endoscopy.Classification.DiscreteProducts
import Langlands.Endoscopy.Classification.StableHeckeSquares

/-! # Simultaneous extension of the local factors of a copy -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open MeasureTheory Parameter.GlobalGL
open _root_.AlgebraicGeometry Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Analysis.OperatorIdeals
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o d b l α β

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}

structure JointExtensions (T : D.Places) where
  main : B.ReflectedPlace x
  aux : ∀ v, (T.aux v).table.ReflectedPlace (T.aux v).key

namespace Assembly
variable (A : Assembly T)

include A in
theorem positive : 0 < x.G.degree := by
  have hm : (D.index D.first).val ∈ D.blocks.sum := (D.index D.first).property
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hm
  rw [← A.degree, Parameter.GlobalGL.degree, hs]
  change 0 < (Multiset.map Block.degree ((D.index D.first).val ::ₘ s)).sum
  rw [Multiset.map_cons, Multiset.sum_cons]
  exact add_pos_of_pos_of_nonneg
    (Nat.mul_pos (D.index D.first).val.m.pos (D.index D.first).val.n.pos) (Nat.zero_le _)

def extensions (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (he : x.G.kind = .evenO) (F : ∀ v, (A.globalization.jointGroup v).Reflection) :
    JointExtensions T where
  main := .of_even (F none) he A.positive (M.regular none)
  aux v := .of_even (F (some v)) ((T.aux v).kind.trans he)
    (by rw [(T.aux v).degree]; exact A.positive) (M.regular (some v))

abbrev ConnectedTuple := ∀ v, (A.globalization.jointGroup v).onIdentity.Irr.{g,r}

def Above (a : A.ConnectedTuple) : Prop :=
  ∀ v, ∃ π : (A.globalization.jointGroup v).Irr.{g,r}, LocalGroup.Above π (a v)

end Assembly

namespace JointExtensions
variable {A : Assembly T} (R : JointExtensions T)

abbrev Row (a : A.ConnectedTuple) :=
  ↥(R.main.labels (a none)) × (∀ v : T.V, ↥((R.aux v).labels (a (some v))))

def average (A : Assembly T) (f : B.S.Test (B.P x).group) (w : T.Tests) :
    ∀ v, (A.globalization.jointGroup v).IdentityTest :=
  A.globalization.jointTest (R.main.average f) (fun v => (R.aux v).average (w v))

def choice (A : Assembly T) : ∀ v, (A.globalization.jointGroup v).ComponentChoice
  | none => R.main.choice
  | some v => (R.aux v).choice

/-- Each extension tuple is counted once, regardless of the size of the
orbit of the connected representation at any of the places. -/
theorem sum {a : A.ConnectedTuple} (ha : A.Above a) (f : B.S.Test (B.P x).group) (w : T.Tests) :
    ∑ k : R.Row a, B.S.theta (B.P x).group k.1.val f * T.rowTrace (fun v => (k.2 v).val) w =
      2 ^ Fintype.card (Option T.V) * ∏ v, (A.globalization.jointGroup v).onIdentity.theta (a v)
        ((A.globalization.jointGroup v).inside (R.average A f w v)) := by
  obtain ⟨π,hπ⟩ := ha none
  let Y := fun v : T.V => ↥((R.aux v).labels (a (some v)))
  let θ := fun (v : T.V) (τ : Y v) =>
    (T.aux v).table.S.theta ((T.aux v).table.P (T.aux v).key).group τ.val (w v)
  let z := fun v : Option T.V => (A.globalization.jointGroup v).onIdentity.theta (a v)
    ((A.globalization.jointGroup v).inside (R.average A f w v))
  have hs : (∑ y : ∀ v, Y v, ∏ v, θ v (y v)) = ∏ v : T.V, 2 * z (some v) := by
    rw [← Fintype.prod_sum θ]
    apply Finset.prod_congr rfl
    intro v _
    obtain ⟨ρ,hρ⟩ := ha (some v)
    exact (R.aux v).sum hρ (w v)
  have h0 : (∑ τ : ↥(R.main.labels (a none)), B.S.theta (B.P x).group τ.val f) = 2 * z none :=
    R.main.sum hπ f
  rw [Fintype.sum_prod_type]
  change (∑ τ : ↥(R.main.labels (a none)), ∑ y : ∀ v, Y v,
    B.S.theta (B.P x).group τ.val f * ∏ v, θ v (y v)) = 2 ^ Fintype.card (Option T.V) * ∏ v, z v
  simp_rw [← Finset.mul_sum, hs]
  rw [← Finset.sum_mul, h0, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.prod_option, Fintype.card_option, pow_succ]
  ring

variable (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})

/-- The choices of connected labels come from a single automorphic copy.
The scalar in its expansion is independent of the local tests. -/
theorem copy (factor : LateTensorFactorStatement.{g,r,l})
    [∀ v : FinitePlace M.F, TotallyDisconnectedSpace (PlaceGroupPoints M.F M.X.G (.inr v))]
    [∀ v, SecondCountableTopology (A.globalization.jointGroup v).X]
    (outside : ∀ v y, (M.tensor.coordinates (ofPlace M.F M.X.G (.inr (M.place v)) y)).2 = 1)
    (j : M.discrete.Parts)
    (trace : ∀ t, IsTraceClass (M.discrete.copyOp j (M.tensor.test t))) :
    ∃ (a : A.ConnectedTuple) (b : ℂ),
      (∀ v, ∃ H : (A.globalization.jointGroup v).CopyFactor.{g,r} M.discrete j
        (M.place v) (M.localPoints v).symm, H.connected = a v) ∧ A.Above a ∧
      ∀ f w, M.discrete.character j (M.tensor.test (R.average A f w)) =
        b / 2 ^ Fintype.card (Option T.V) *
          ∑ k : R.Row a, B.S.theta (B.P x).group k.1.val f * T.rowTrace (fun v => (k.2 v).val) w := by
  let := M.regular
  obtain ⟨H,b,_,_,_,h,_⟩ := factor A.globalization.jointGroup (R.choice A) M.tensor M.place
    (fun v => (M.localPoints v).symm) ⟨M.injective,M.local_eq,outside⟩ M.discrete j trace
  let a : A.ConnectedTuple := fun v => (H v).connected
  have ha : A.Above a := fun v => ⟨_,(H v).above⟩
  refine ⟨a,b,fun v => ⟨H v,rfl⟩,ha,fun f w => ?_⟩
  have hz : (2 : ℂ) ^ Fintype.card (Option T.V) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [h, R.sum ha, ← mul_assoc, div_mul_cancel₀ _ hz]

end JointExtensions
end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts

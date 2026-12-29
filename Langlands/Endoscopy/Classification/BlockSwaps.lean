import Langlands.Endoscopy.Classification.MarkedStage
import Mathlib.GroupTheory.Perm.Support

/-! # Equal GL blocks and unsigned permutations -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
universe u v w i g r o a t
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace Presentation
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.Presentation x)

def blockSwap {j k : Fin p.t} (h : p.gl j = p.gl k) : p.blockStabilizer :=
  ⟨Equiv.swap j k,Equiv.apply_swap_eq_self h⟩

theorem swap_refl {j k : Fin p.t} (h : p.gl j = p.gl k) :
    p.permGen (p.blockSwap h) * p.reflGen j = p.reflGen k * p.permGen (p.blockSwap h) := by
  refine Prod.ext rfl (Weyl.ext ?_ ?_)
  · change (0 : Fin p.t → ZMod 2) + Pi.single j 1 ∘ ⇑(Equiv.swap j k)⁻¹ =
      Pi.single k 1 + (0 : Fin p.t → ZMod 2) ∘ ⇑(1 : Equiv.Perm (Fin p.t))⁻¹
    funext b
    simp [Pi.single_apply,Equiv.swap_apply_eq_iff]
  · change Equiv.swap j k * 1 = 1 * Equiv.swap j k
    rw [one_mul,mul_one]

theorem perm_of_swaps {H : Type t} [Monoid H] (ρ : p.Normalizer →* H)
    (sw : ∀ {j k : Fin p.t}, j ≠ k → ∀ h : p.gl j = p.gl k,
      ρ (p.permGen (p.blockSwap h)) = 1) (σ : p.blockStabilizer) : ρ (p.permGen σ) = 1 := by
  by_cases e : σ.val = 1
  · rw [show σ = 1 from Subtype.ext e,map_one,map_one]
  obtain ⟨j,hj⟩ : ∃ j, σ.val j ≠ j := by
    by_contra! h
    exact e (Equiv.ext h)
  have he : p.gl j = p.gl (σ.val j) := (σ.property j).symm
  have ih := perm_of_swaps ρ sw (p.blockSwap he * σ)
  rwa [map_mul,map_mul,sw hj.symm he,one_mul] at ih
termination_by σ.val.support.card
decreasing_by exact Equiv.Perm.card_support_swap_mul hj

end Presentation

namespace Transfers.Operators
section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- A condition on transpositions of two equal GL blocks, on each inducing class. -/
def BlockSwaps (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ (c : p.Class) {j k : Fin p.t}, j ≠ k → ∀ h : p.gl j = p.gl k,
    R.pairedOp p c (p.permGen (p.blockSwap h)) = 1

theorem BlockSwaps.of_injective (h : Function.Injective p.gl) : R.BlockSwaps p :=
  fun _ _ _ ne e => (ne (h e)).elim

theorem BlockSwaps.permutation (s : R.BlockSwaps p) (l : R.ActionLaws p) (c : p.Class)
    (σ : p.blockStabilizer) : R.pairedOp p c (p.permGen σ) = 1 :=
  p.perm_of_swaps (action (l.unit c) (l.translates c).choose_spec.1 (l.translates c).choose_spec.2
    (l.extension c)) (s c) σ

theorem BlockSwaps.reflections (s : R.BlockSwaps p) (l : R.ActionLaws p) (c : p.Class)
    (j k : Fin p.t) (h : p.gl j = p.gl k) : R.pairedOp p c (p.reflGen j) =
      R.pairedOp p c (p.reflGen k) := by
  obtain ⟨_,hn,hc⟩ := l.translates c
  have e := congrArg (R.pairedOp p c) (p.swap_refl h)
  rwa [pairedOp_mul hn hc (l.extension c),pairedOp_mul hn hc (l.extension c),
    s.permutation l c,one_mul,mul_one] at e

theorem BlockSwaps.value (s : R.BlockSwaps p) (l : R.ActionLaws p) {a b : p.Word}
    (σ : p.blockStabilizer) (he : p.word a = p.word b * p.permGen σ)
    (f : B.S.Test (B.P x).group) : R.value p a f = R.value p b f := by
  unfold Operators.value
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ => ?_)
  obtain ⟨_,hn,hc⟩ := l.translates ((B.packet p.residual).toSupport j)
  dsimp only
  rw [selfMap_eq_pairedOp,selfMap_eq_pairedOp,he,pairedOp_mul hn hc (l.extension _),
    s.permutation l,mul_one]

end

variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

theorem ReflectionScalars.descent_of_swaps (h : R.ReflectionScalars p) (s : R.BlockSwaps p)
    (l : R.ActionLaws p) : R.Descent p := by
  apply l.descent_of_reflections
  intro c
  refine ⟨s.permutation l c,fun j hj => h.bad j hj c,s.reflections l c,?_⟩
  intro j hj k he
  obtain ⟨n,hn⟩ := c.property
  have eq : (B.packet p.residual).toSupport n = c := Subtype.ext hn
  subst c
  apply LinearMap.ext
  intro v
  exact (h.retained j hj k he n v).trans (l.residual n (e k) v).symm

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable

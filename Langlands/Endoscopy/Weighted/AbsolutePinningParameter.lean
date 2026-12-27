import Langlands.Endoscopy.Weighted.DiagramWallPairs

/-! # Pinning coefficients and the normalizer word parameter -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Principal Multiplicative Matrix FoldedLift
open scoped Classical MatrixGroups

variable {J X Y K : Type} [AddCommGroup X] [AddCommGroup Y] [Field K]
  {Λ M N : Type*} [Group Λ] [CommGroup M] [CommGroup N] {Z : TorusComplex Λ M N}
  {Q : RootDatum J X Y} (U : AbsoluteTorus Q Z Kˣ)
  {S : Finset J} {v : N} {c : J → Kˣ}

/-- The scalar equations on the simple summands of an invariant vector. -/
def FixedCoefficients (S : Finset J) (v : N) (c : J → Kˣ) : Prop :=
  ∀ j ∈ S, U.root j v * c (U.τ j) = c j

variable {U}

theorem coefficients_of_fixed_sum {V : Type*} [AddCommGroup V]
    (line : J → K →+ V)
    (ind : ∀ f : J → K, (∑ j ∈ S, line j (f j)) = 0 → ∀ j ∈ S, f j = 0)
    (hτ : ∀ j, j ∈ S ↔ U.τ j ∈ S) (a : V →+ V)
    (act : ∀ j ∈ S, ∀ t, a (line (U.τ j) t) = line j ((U.root j v : K) * t))
    (fixed : a (∑ j ∈ S, line j (c j)) = ∑ j ∈ S, line j (c j)) :
    U.FixedCoefficients S v c := by
  have he : (∑ j ∈ S, line j ((U.root j v : K) * (c (U.τ j) : K))) = ∑ j ∈ S, line j (c j) := by
    rw [← fixed,map_sum]
    refine Finset.sum_bij (fun j _ => U.τ j) (fun j hj => (hτ j).mp hj)
      (fun _ _ _ _ e => U.τ.injective e) ?_ (fun j hj => (act j hj _).symm)
    intro k hk
    exact ⟨U.τ.symm k,(hτ _).mpr (by rwa [Equiv.apply_symm_apply]),U.τ.apply_symm_apply _⟩
  have hz := ind (fun j => (U.root j v : K) * (c (U.τ j) : K) - (c j : K)) (by
    simp only [map_sub,Finset.sum_sub_distrib,he,sub_self])
  exact fun j hj => Units.ext (sub_eq_zero.mp (hz j hj))

variable {O : Finset J} {σ : Equiv.Perm O} {H : Type*} [Group H] {h : Λ}
  {B : ReflectionBlock Z h (O → Kˣ)} {j : M →* H} {n m : H}

/-- Agreement of the tuple in the block with the absolute coordinates
on the highest lifts. -/
structure Realizes (U : AbsoluteTorus Q Z Kˣ) (B : ReflectionBlock Z h (O → Kˣ))
    (σ : Equiv.Perm O) : Prop where
  coroot : B.coroot = U.coroots O
  root : B.root = U.roots O
  twist : B.θ = permute O σ
  pull : ∀ k : O, (σ k).val = U.τ k.val

namespace Realizes
variable (e : U.Realizes B σ) (hc : U.FixedCoefficients S v c)
include e hc

theorem ordinary (hs : O ⊆ S) (φ : (O → SL(2,K)) →* H)
    (hd : ∀ t, φ (fun k => FoldedLift.diagonal (t k)) = j (U.coroots O t))
    (hn : n = φ (fun _ => reflection K))
    (hm : m = φ (fun k => rescale ![c k.val,1] (reflection K))) : B.WordParameter j v n m := by
  refine ⟨fun k => c k.val,?_,?_⟩
  · rw [e.root,e.twist]
    funext k
    change U.root k.val v * c (σ k).val = _
    rw [e.pull,hc _ (hs k.property)]
  · rw [e.coroot,hn,hm,← hd,← map_mul]
    exact congrArg φ (funext fun k => ordinary_reflection _)

variable (leg : O → Bool → J) (hl : ∀ k b, leg k b ∈ S)
  (hr : ∀ k, Q.root k.val = Q.root (leg k false) + Q.root (leg k true))
  (ht : ∀ k, ∃ b, U.τ (leg k false) = leg (σ k) b ∧ U.τ (leg k true) = leg (σ k) (!b))
include hl hr ht

omit e in
theorem pair (k : O) : U.root k.val v * (c (leg (σ k) false) * c (leg (σ k) true)) =
    c (leg k false) * c (leg k true) := by
  have he : U.root k.val v = U.root (leg k false) v * U.root (leg k true) v := by
    have hh : Q.rootSpanMem ℤ k.val = Q.rootSpanMem ℤ (leg k false) + Q.rootSpanMem ℤ (leg k true) :=
      Subtype.ext (hr k)
    change U.ad v (ofAdd (Q.rootSpanMem ℤ k.val)) = _
    rw [hh,ofAdd_add,map_mul]; rfl
  have hp : c (leg (σ k) false) * c (leg (σ k) true) = c (U.τ (leg k false)) * c (U.τ (leg k true)) := by
    obtain ⟨b,h₁,h₂⟩ := ht k
    rw [h₁,h₂]
    cases b
    · rfl
    · exact mul_comm _ _
  rw [he,hp,mul_mul_mul_comm,hc _ (hl k false),hc _ (hl k true)]

variable [CharZero K]

theorem folded (φ : (O → SL(3,K)) →* H)
    (hd : ∀ t, φ (fun k => highest (t k)) = j (U.coroots O t))
    (hn : n = φ (fun _ => longest K))
    (hm : m = φ (fun k => rescale ![c (leg k false) * c (leg k true),c (leg k true),1]
      (pinned K (reflection K)))) : B.WordParameter j v n m := by
  refine ⟨fun k => c (leg k false) * c (leg k true) / twoUnit K,?_,?_⟩
  · rw [e.root,e.twist]
    funext k
    change U.root k.val v * (c (leg (σ k) false) * c (leg (σ k) true) / twoUnit K) = _
    rw [← mul_div_assoc,pair hc leg hl hr ht k]
  · rw [e.coroot,hn,hm,← hd,← map_mul]
    exact congrArg φ (funext fun k => folded_reflection _ _)

end Realizes

section Diagram
open Nonstandard DiagramRootSymmetry
variable {D D' E A A' L G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A A'}
  {P : DiagramRootTable T} {C : DiagramAmbient P L G} [Fintype D.I]
  {Λ₀ : Type} [Group Λ₀] {a : DiagramRootSymmetry C Λ₀} {h₀ : Λ₀} {i : a.Pos}
  (w : a.AdjacentChamber h₀ i) (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Z₀ : TorusComplex Λ₀ M N}

theorem geometric_realizes (R : AbsoluteTorus D.datum Z₀ Kˣ)
    (hτ : ∀ j, diagramRestriction C (R.τ j) = diagramRestriction C j)
    (ha : R.Acts h₀ (C.wallReflection hb i.val).val.weightEquiv
      (C.wallReflection hb i.val).val.coweightEquiv) :
    R.Realizes (geometricBlock w hb R hτ ha) (C.onHighest i.val R.τ hτ) :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

theorem dual_realizes (R : AbsoluteTorus D.datum.flip Z₀ Kˣ)
    (hτ : ∀ j, diagramRestriction C (R.τ j) = diagramRestriction C j)
    (ha : R.Acts h₀ (C.wallReflection hb i.val).val.coweightEquiv
      (C.wallReflection hb i.val).val.weightEquiv) :
    R.Realizes (dualBlock w hb R hτ ha) (C.onHighest i.val R.τ hτ) :=
  ⟨rfl,rfl,rfl,fun _ => rfl⟩

variable {X₀ Y₀ : Type} [AddCommGroup X₀] [AddCommGroup Y₀] {Q₀ : RootDatum D.I X₀ Y₀}
  {R : AbsoluteTorus Q₀ Z₀ Kˣ} {r : Roots C} {d : D.I → Kˣ}
  {B₀ : ReflectionBlock Z₀ h₀ (C.highestLifts r → Kˣ)}
  {hτ : ∀ j, diagramRestriction C (R.τ j) = diagramRestriction C j}
  (e : R.Realizes B₀ (C.onHighest r R.τ hτ)) (hc : R.FixedCoefficients (C.lifts r) v d)

include e hc in
theorem Realizes.single_parameter (hm : ¬C.multiple r)
    (φ : (C.highestLifts r → SL(2,K)) →* H)
    (hd : ∀ t, φ (fun k => FoldedLift.diagonal (t k)) = j (R.coroots (C.highestLifts r) t))
    (hn : n = φ (fun _ => reflection K))
    (hm' : m = φ (fun k => rescale ![d k.val,1] (reflection K))) : B₀.WordParameter j v n m :=
  e.ordinary hc (by rw [DiagramAmbient.highestLifts,ite_eq_right hm]) φ hd hn hm'

include hb e hc in
theorem Realizes.pair_parameter [CharZero K] (p : C.WallPairs r)
    (hr : ∀ k, Q₀.root k.val = Q₀.root (p.leg k false) + Q₀.root (p.leg k true))
    (hs : ∀ x y z, D.datum.root x = D.datum.root y + D.datum.root z →
      D.datum.root (R.τ x) = D.datum.root (R.τ y) + D.datum.root (R.τ z))
    (φ : (C.highestLifts r → SL(3,K)) →* H)
    (hd : ∀ t, φ (fun k => highest (t k)) = j (R.coroots (C.highestLifts r) t))
    (hn : n = φ (fun _ => longest K))
    (hm : m = φ (fun k => rescale ![d (p.leg k false) * d (p.leg k true),d (p.leg k true),1]
      (pinned K (reflection K)))) : B₀.WordParameter j v n m :=
  e.folded hc p.leg (fun k b => C.mem_lifts.mpr (p.restrict k b)) hr
    (fun k => p.permutes hb k R.τ hτ hs) φ hd hn hm

end Diagram
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus

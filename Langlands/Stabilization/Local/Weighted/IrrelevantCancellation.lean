import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Transition characters at an irrelevant Levi -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v p j n

/-- The two sources of a nontrivial character in MW II.1.14(22).
In the second case `b` represents the norm obstruction. -/
def DetectsSupport {I : Type*} (L : Filter I) {J : Type j} [Group J]
    (χ : I → J →* ℂˣ) : Prop :=
  (Nontrivial J ∧ ∀ᶠ i in L, Function.Injective (χ i)) ∨
  ∃ (N : Type n) (_ : CommGroup N) (_ : Finite N) (b : I → N) (q : J →* (N →* ℂˣ)),
    Function.Surjective q ∧ ∀ᶠ i in L, b i ≠ 1 ∧ ∀ j, χ i j = q j (b i)

/-- The local action of the composite transition on distributions, from
MW II.1.14(11), (21). A representative for the multiplied test need only
realize the right evaluation on the given distribution and local filter. -/
def TransitionAt (A : Tests.{u,v}) (L : Filter A.Index) (δ σ : Dist A)
    (phase : A.Index → ℂˣ) : Prop :=
  ∀ f : A.Q, ∃ g : A.Q, σ f = δ g ∧ ∀ᶠ i in L, A.eval i g = (phase i : ℂ) * A.eval i f

/-- One coset in MW II.1.14(10). `P` is the group of pairs, `Z` the shifts
and `J` the finite character image. `S` includes the common scalar and
the transpose of transfer after identifying the auxiliary data. -/
def IrrelevantCoset {Z : Type*} [Group Z] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Y : Z → V) : Prop :=
  ∃ (P : Type p) (_ : Group P) (J : Type j) (_ : Group J) (_ : Fintype J)
    (π : P →* Z) (q : P →* J) (A : Tests.{u,v}) (L : Filter A.Index) (δ : Dist A)
    (χ : A.Index → J →* ℂˣ) (σ : P → Dist A) (S : Dist A →ₗ[ℂ] V),
    Function.Surjective π ∧ Function.Surjective q ∧ δ ∈ geometricAt A L ∧
    DetectsSupport.{j,n,v} L χ ∧
    (∀ x, TransitionAt A L δ (σ x) (fun i => χ i (q x))) ∧ ∀ x, Y (π x) = S (σ x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.DetectsSupport
#check Langlands.Stabilization.Local.Weighted.IrrelevantCoset

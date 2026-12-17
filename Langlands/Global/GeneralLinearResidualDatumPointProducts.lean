import Langlands.Global.GeneralLinearResidualDatumPointEvaluation
import Langlands.Global.GeneralLinearResidualDatumInversionContinuation

/-! # From products at adelic points to products for the initial pairing -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
variable {b : ℕ} {α X : Type*} (s : X → Fin b → ℂ) (L : Fin b → α) (w : Equiv.Perm (Fin b))

/-- Functions agreeing with an inversion expansion at all points of a
parameter family with sufficiently large ordered gaps. -/
def gapProductSpan : Submodule ℂ (X → ℂ) where
  carrier := {g | ∃ f ∈ inversionProductSpan L w, ∃ A : ℝ,
    ∀ x, (∀ j k, j < k → A < (s x j).re - (s x k).re) → f (s x) = g x}
  zero_mem' := ⟨0, Submodule.zero_mem _, 0, fun _ _ => rfl⟩
  add_mem' := by
    rintro g h ⟨f, hf, A, ha⟩ ⟨e, he, B, hb⟩
    refine ⟨f + e, Submodule.add_mem _ hf he, max A B, fun x hx => ?_⟩
    exact congrArg₂ (· + ·) (ha x fun j k hjk => (le_max_left A B).trans_lt (hx j k hjk))
      (hb x fun j k hjk => (le_max_right A B).trans_lt (hx j k hjk))
  smul_mem' := by
    rintro c g ⟨f, hf, A, ha⟩
    exact ⟨c • f, Submodule.smul_mem _ _ hf, A, fun x hx => congrArg (c • ·) (ha x hx)⟩

variable {s L w}
theorem gapProductSpan.congr {f g : X → ℂ} (hf : f ∈ gapProductSpan s L w) {A : ℝ}
    (he : ∀ x, (∀ j k, j < k → A < (s x j).re - (s x k).re) → f x = g x) :
    g ∈ gapProductSpan s L w := by
  obtain ⟨p, hp, B, hb⟩ := hf
  exact ⟨p, hp, max B A, fun x hx => (hb x fun j k hjk =>
    (le_max_left B A).trans_lt (hx j k hjk)).trans (he x fun j k hjk =>
      (le_max_right B A).trans_lt (hx j k hjk))⟩

theorem gapProductSpan.comp {Y : Type*} {g : X → ℂ} (hg : g ∈ gapProductSpan s L w)
    (t : Y → X) : g ∘ t ∈ gapProductSpan (s ∘ t) L w := by
  obtain ⟨p, hp, A, ha⟩ := hg
  exact ⟨p, hp, A, fun y => ha (t y)⟩

namespace DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    (hc : C.HasCorootChart) (hb : 0 < b) (φ : AdelicGL F (a + 1) → ℂ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)

/-- The singleton parameter with both real and imaginary coordinates variable. -/
def singletonParameter (d : Fin b → ℕ) (hb : 0 < b)
    (x : DatumCentreSpace d × IntervalCentreEuclideanSpace (datumSingletonChart d hb).m
      (datumSingletonChart d hb).d) : Fin b → ℂ :=
  (datumSingletonChart d hb).planeParameter x.1 x.2

/-- Pointwise inversion expansions, allowing a different gap threshold at
each adelic point. -/
def HasPointInversionProducts (L : Fin b → α) : Prop :=
  ∀ i : Fin C.l, ∀ p : AdelicGroupPoints F G,
    C.pointIntertwiner φ i p ∘ singletonParameter d hb ∈
      gapProductSpan (singletonParameter d hb) L (C.weylSlot hc i)

variable {C hc hb φ}
/-- Only finitely many pointwise expansions are needed for each average. -/
theorem HasPointInversionProducts.initial [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)}
    (H : C.HasPointInversionProducts hc hb φ L)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    C.HasInitialInversionProducts hc hb φ L := by
  intro i
  obtain ⟨n, p, c, A, he⟩ := C.exists_initialPlaneCoefficient_sum hS hφ hb i
  have hsum : (∑ j, c j • (C.pointIntertwiner φ i (p j) ∘ singletonParameter d hb)) ∈
      gapProductSpan (singletonParameter d hb) L (C.weylSlot hc i) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H i (p j))
  obtain ⟨f, hf, B, hB⟩ := hsum
  refine ⟨f, hf, max B A, fun u hu v => ?_⟩
  have hx := hB (u,v) (fun j k hjk => by
    simp only [singletonParameter, singleton_re]
    exact (le_max_left B A).trans_lt (hu j k hjk))
  rw [Finset.sum_apply] at hx
  exact hx.trans (he u (fun j k hjk => (le_max_right B A).trans_lt (hu j k hjk)) v).symm

end DatumGramContour
end Langlands.Global.GeneralLinearResidual

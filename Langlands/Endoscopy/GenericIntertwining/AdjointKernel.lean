import Langlands.Endoscopy.GenericIntertwining.SameLevi
import Langlands.Representation.Plancherel.OppositeIntertwiningHermitianAdjunction

/-! # The Hermitian integrand for two parabolics with a common Levi -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.LeviParabolic
open Aubert.General Plancherel.OppositeIntertwiningHermitianAdjunction

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {M : Subgroup G} {P Q : LeviParabolic M}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Measured representatives in the target radical for the possibly
nonnormal quotient of a common-Levi integral. -/
structure MeasuredSlice (P Q : LeviParabolic M)
    [MeasurableSpace (WeylQuotient P.N Q.N 1)] (ν : Measure X)
    (ξ : Measure (WeylQuotient P.N Q.N 1)) where
  point : X → Q.N
  measured : MeasurePreserving (fun x => Quotient.mk _ (point x)) ν ξ

section Slice
variable [MeasurableSpace (WeylQuotient P.N Q.N 1)] {ξ : Measure (WeylQuotient P.N Q.N 1)}
    {J : (P.toParabolic.ind π).IntertwiningMap (Q.toParabolic.ind π)}

theorem MeasuredSlice.test (b : P.MeasuredSlice Q ν ξ) (hj : P.Realizes Q π ξ J)
    (f : P.toParabolic.sections π) (k : G) (ℓ : SmoothDual π) :
    Integrable (fun x => ℓ.val (P.toParabolic.eval π f ((b.point x : G) * k))) ν ∧
    (∫ x, ℓ.val (P.toParabolic.eval π f ((b.point x : G) * k)) ∂ν) =
      ℓ.val (Q.toParabolic.eval π (J f) k) := by
  obtain ⟨F, he, hF⟩ := hj f k
  have e : (fun x => ℓ.val (P.toParabolic.eval π f ((b.point x : G) * k))) =
      (fun x => ℓ.val (F (Quotient.mk _ (b.point x)))) := by
    funext x
    rw [he, inv_one, one_mul]
  rw [e]
  refine ⟨b.measured.integrable_comp_of_integrable (hF ℓ).1, ?_⟩
  have hm := (hF ℓ).1.aestronglyMeasurable
  rw [← b.measured.map_eq] at hm
  rw [← integral_map b.measured.measurable.aemeasurable hm, b.measured.map_eq]
  exact (hF ℓ).2

end Slice

theorem radical_eval (hP : IsUnimodularModulus P.N P.closed) (f : P.toParabolic.sections π)
    (n : P.N) (k : G) : P.toParabolic.eval π f ((n : G) * k) = P.toParabolic.eval π f k := by
  let p : P.P := ⟨n, P.split.unipotent_le n.property⟩
  have hp : P.toParabolic.half.toMonoidHom p = 1 :=
    closedHalfCharacter_unipotent P.split P.closed hP n
  have he : P.toParabolic.eval π f ((n : G) * k) = (P.toParabolic.half.toMonoidHom p : ℂ) •
      π (P.split.projection p) (P.toParabolic.eval π f k) := f.1.2 p k
  rw [he, hp, Units.val_one, one_smul, show P.split.projection p = 1 from
    P.split.projection_unipotent n, map_one]
  rfl

theorem eval_fixed (f : P.toParabolic.sections π) :
    ∃ L : OpenSubgroup G, ∀ k : G, ∀ g ∈ (L : Subgroup G),
      P.toParabolic.eval π f (k * g) = P.toParabolic.eval π f k := by
  obtain ⟨L, hL⟩ := Induction.smoothInduced_smooth P.P
    (twist P.toParabolic.half.toMonoidHom (π.comp P.split.projection)) f
  refine ⟨L, fun k g hg => ?_⟩
  have e : P.toParabolic.ind π g f = f := hL ⟨g, hg⟩
  exact congrArg (fun r => P.toParabolic.eval π r k) e

variable {χ χ' : M →* ℂˣ}

/-- The scalar integrand before taking either radical integral. -/
def adjointKernel (b : InvariantPositiveForm π)
    (f : P.toParabolic.sections (twist χ π))
    (g : Q.toParabolic.sections (twist χ' π)) (k : G) : ℂ :=
  b.inner (P.toParabolic.eval _ f k) (Q.toParabolic.eval _ g k)

namespace adjointKernel

variable (b : InvariantPositiveForm π) (f : P.toParabolic.sections (twist χ π))
    (g : Q.toParabolic.sections (twist χ' π))

theorem fixed :
    ∃ L : OpenSubgroup G, ∀ k : G, ∀ u ∈ (L : Subgroup G),
      adjointKernel b f g (k * u) = adjointKernel b f g k := by
  obtain ⟨U, hu⟩ := eval_fixed f
  obtain ⟨W, hw⟩ := eval_fixed g
  refine ⟨U ⊓ W, fun k u h => ?_⟩
  obtain ⟨h₁, h₂⟩ := OpenSubgroup.mem_inf.mp h
  rw [adjointKernel, hu _ _ h₁, hw _ _ h₂]
  rfl

theorem common (hp : IsUnimodularModulus P.N P.closed) (hq : IsUnimodularModulus Q.N Q.closed)
    (u : G) (h : u ∈ P.N ⊓ Q.N) (k : G) :
    adjointKernel b f g (u * k) = adjointKernel b f g k := by
  unfold adjointKernel
  exact congrArg₂ b.inner (radical_eval hp f ⟨u, h.1⟩ k) (radical_eval hq g ⟨u, h.2⟩ k)

private theorem levi_eval (m : M) (k : G) :
    P.toParabolic.eval _ f ((m : G) * k) =
      (P.toParabolic.half.toMonoidHom ⟨m, P.split.levi_le m.2⟩ : ℂ) •
        (χ m : ℂ) • π m (P.toParabolic.eval _ f k) := by
  let p : P.P := ⟨m, P.split.levi_le m.2⟩
  have he : P.toParabolic.eval _ f ((m : G) * k) =
      (P.toParabolic.half.toMonoidHom p : ℂ) • (χ (P.split.projection p) : ℂ) •
        π (P.split.projection p) (P.toParabolic.eval _ f k) := f.1.2 p k
  rw [he, show P.split.projection p = m from P.split.projection_levi m]

theorem levi (hs : IsSmooth π) (hχ : ∀ m, conj (χ m : ℂ) * (χ' m : ℂ) = 1) (m : M) (k : G) :
    adjointKernel b f g ((m : G) * k) =
      (conj (P.toParabolic.half.toMonoidHom ⟨m, P.split.levi_le m.2⟩ : ℂ) *
        (Q.toParabolic.half.toMonoidHom ⟨m, Q.split.levi_le m.2⟩ : ℂ)) *
          adjointKernel b f g k := by
  unfold adjointKernel
  rw [levi_eval f, levi_eval g, inner_smul_smul (A := SmoothRep.of π hs) b,
    inner_smul_smul (A := SmoothRep.of π hs) b, hχ, one_mul, b.invariant]

theorem forward [MeasurableSpace (WeylQuotient P.N Q.N 1)]
    {ξ : Measure (WeylQuotient P.N Q.N 1)}
    {J : (P.toParabolic.ind (twist χ π)).IntertwiningMap (Q.toParabolic.ind (twist χ π))}
    (hs : IsSmooth π) (ho : IsOpen (χ.ker : Set M))
    (hq : IsUnimodularModulus Q.N Q.closed) (r : P.MeasuredSlice Q ν ξ)
    (hj : P.Realizes Q (twist χ π) ξ J) (k : G) :
    Integrable (fun x => adjointKernel b f g ((r.point x : G) * k)) ν ∧
      (∫ x, adjointKernel b f g ((r.point x : G) * k) ∂ν) =
        b.inner (Q.toParabolic.eval _ (J f) k) (Q.toParabolic.eval _ g k) := by
  let ℓ : SmoothDual (twist χ π) :=
    twistFunctional (A := SmoothRep.of π hs) b χ ho (Q.toParabolic.eval _ g k)
  obtain ⟨hi, he⟩ := r.test hj f k ℓ
  have h : (fun x => adjointKernel b f g ((r.point x : G) * k)) =
      fun x => conj (ℓ.val (P.toParabolic.eval _ f ((r.point x : G) * k))) := by
    funext x
    rw [adjointKernel, radical_eval hq g]
    exact (b.conj_inner_symm _ _).symm
  rw [h]
  refine ⟨integrable_conj hi, ?_⟩
  rw [integral_conj, he]
  exact b.conj_inner_symm _ _

theorem backward [MeasurableSpace (WeylQuotient Q.N P.N 1)]
    {ξ : Measure (WeylQuotient Q.N P.N 1)}
    {J : (Q.toParabolic.ind (twist χ' π)).IntertwiningMap (P.toParabolic.ind (twist χ' π))}
    (hs : IsSmooth π) (ho : IsOpen (χ'.ker : Set M))
    (hp : IsUnimodularModulus P.N P.closed) (r : Q.MeasuredSlice P ν ξ)
    (hj : Q.Realizes P (twist χ' π) ξ J) (k : G) :
    Integrable (fun x => adjointKernel b f g ((r.point x : G) * k)) ν ∧
      (∫ x, adjointKernel b f g ((r.point x : G) * k) ∂ν) =
        b.inner (P.toParabolic.eval _ f k) (P.toParabolic.eval _ (J g) k) := by
  let ℓ : SmoothDual (twist χ' π) :=
    twistFunctional (A := SmoothRep.of π hs) b χ' ho (P.toParabolic.eval _ f k)
  have h : (fun x => adjointKernel b f g ((r.point x : G) * k)) =
      fun x => ℓ.val (Q.toParabolic.eval _ g ((r.point x : G) * k)) := by
    funext x
    rw [adjointKernel, radical_eval hp f]
    rfl
  rw [h]
  exact r.test hj g k ℓ

end adjointKernel
end Langlands.Endoscopy.GenericIntertwining.LeviParabolic

import Langlands.Stabilization.Geometric.Descent.UnipotentSourceFibre
import Langlands.Stabilization.Geometric.Descent.ExceptionalPeriod

/-! # The adelic sum from matched descendant sources -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe s t

namespace Langlands.Stabilization.Geometric.Descent

open RationalFibre Parameter UnipotentSource

variable {F : Type} [Field F] [NumberField F] {P : CoefficientSystem.{0,0,0,0} F}
    {W : P.Resolved} {G Q : GlobalKGroup F}

namespace UnipotentSource.Correspondence

variable {H : Component F} {x : H.points} {J : Type t} {T : J → RationalTerm.{s} H x}
    {A : CoefficientCase.{0,0,0,0} F} {hA : A ∈ W.cases} {L : Labels T A.V}
    (M : Correspondence T L hA) (hc : A.C.EllipticComparison)

include M hc in
/-- A single realization of the source fibres bounds support for all
parameters and all unipotent indices at the anchor simultaneously. -/
theorem finite_coeff :
    (Function.support fun p : Σ j, (T j).U => (T p.1).coeff p.2).Finite := by
  have hi : Function.Injective (some : (Σ j, (T j).U) → Option (Σ j, (T j).U)) :=
    fun _ _ h => Option.some.inj h
  refine (((UnipotentSource.finite hA hc).image M.target).preimage hi.injOn).subset ?_
  rintro ⟨j,u⟩ hu
  obtain ⟨i,hi⟩ := M.cover j u
  refine ⟨i, ?_, hi⟩
  rw [Function.mem_support, M.coeff_eq _ _ _ hi]
  exact hu

include M hc in
theorem finite_reference : (Function.support fun j => (T j).reference).Finite := by
  refine ((M.finite_coeff hc).image Sigma.fst).subset ?_
  intro j hj
  by_contra h
  have he (u : (T j).U) : (T j).coeff u = 0 := by
    by_contra hu
    exact h ⟨⟨j,u⟩, hu, rfl⟩
  apply hj
  simp [RationalTerm.reference, he]

end UnipotentSource.Correspondence

/-- On the strictly smaller cases, a raw family presents the chosen centre
as a kernel. This gives both parts of elliptic comparison. -/
theorem InductionHypothesis.strict_of_raw (B : W.RawFamilies)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))
    {A : CoefficientCase.{0,0,0,0} F} (hm : A ∈ W.cases) (hs : StrictlySmaller A.G G) :
    A.C.EllipticComparison := by
  rcases A with ⟨H, Z, χ, S, T, D, C⟩
  have hk : ∃ (R : GlobalKGroup F) (r : GlobalCentralExtension H R), Z = r.globalKernel := by
    obtain ⟨R, r, hr, _⟩ := (B.source hm).throughQuotient (Classical.choice H.nonempty)
    exact ⟨R, r, hr⟩
  obtain ⟨R, r, hr⟩ := hk
  subst Z
  exact ih ⟨H, R, r, χ, S, T, D, C⟩ ⟨hm, hs⟩ (Or.inl hs)

namespace MeasuredOrbit

variable {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{0,0,0,0} A} {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}
    {d : RationalFibre q (A.semisimple e)}

theorem Presentation.comparison (Y : Presentation B h d) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases))) :
    Y.X.C.EllipticComparison := by
  have hnc : ¬ CentralΓ q A (A.orbital Y.a) := by rw [CentralΓ, Y.same]; exact hn
  exact ih.strict_of_raw B Y.input.mem (descendantDimension rationalComponentRatio F G Q
    Y.X.H q Y.p.i Y.p.s Y.X.l Y.X.E (fun hc => hnc (Y.p.central_iff.mpr fun _ => hc)))

/-- Choose the stable labels once at each bounded anchor. Present the
source correspondence on each rational class with its measured transfer.
Neither a support bound nor a coefficient sum is required. -/
structure SourceParameters (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases) (e : A.Γ) where
  anchor : AdelicImage q (A.semisimple e) → RationalFibre q (A.semisimple e)
  index : ∀ a, (anchor a).adelicClass = a.val
  J : ∀ a, Nonempty (BoundedRep (B.K h) (anchor a)) → Type t
  term : ∀ a ha, J a ha → RationalTerm.{s} (Q.component (anchor a).val.1) (anchor a).val.2.rep
  factors : ∀ a ha j, (term a ha j).Factors
  labels : ∀ a ha, Labels (term a ha) S
  sources : ∀ a ha z, ∃ Y : Presentation B h (e := e) ((anchor a).adelicBlockEquiv z).val,
    ∃ M : Correspondence (term a ha) (labels a ha) Y.input.mem,
      M.Transfer z (fun b => Y.X.atLabel e (Y.X.D.transfer b))

namespace SourceParameters

variable (R : SourceParameters.{s,t} B h e) (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))

include hn ih in
theorem support (a : AdelicImage q (A.semisimple e)) (ha : Nonempty (BoundedRep (B.K h) (R.anchor a))) :
    (Function.support fun j => (R.term a ha j).reference).Finite := by
  let z := (R.anchor a).adelicBlockEquiv.symm ⟨R.anchor a, rfl⟩
  obtain ⟨Y,M,_⟩ := R.sources a ha z
  exact M.finite_reference (Y.comparison hn ih)

def parameters (hn : ¬ CentralΓ q A e)
    (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases))) :
    AdelicParameters.{s,t} (B.K h) (A.semisimple e) :=
  ⟨R.anchor, R.index, R.J, R.term, R.factors, R.support hn ih⟩

theorem assignments : (R.parameters hn ih).HasAssignments B h e := by
  intro a ha z
  obtain ⟨Y,M,ht⟩ := R.sources a ha z
  exact ⟨Y, ⟨M.assignment (Y.comparison hn ih) z _ ht⟩⟩

/-- The bound on the set of places depends only on the extension. -/
theorem eventually_sum (q : GlobalCentralExtension G Q)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {P : CoefficientSystem.{0,0,0,0} F} {W : P.Resolved} (B : W.RawFamilies)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
      {C : CoefficientFamilies.{0,0,0,0} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
      (e : A.Γ), MassLabel B h e → ∀ (hn : ¬ CentralΓ q A e)
      (ih : InductionHypothesis G (strictCases G (EllipticCase.toCoefficientCase ⁻¹' W.cases)))
      (R : SourceParameters.{s,t} B h e),
        (Function.support (R.parameters hn ih).row).Finite ∧
        C.aEll e = ∑ᶠ a, (R.parameters hn ih).row a := by
  filter_upwards [AdelicParameters.eventually_sum_of_assignments.{0,0,0,s,t} q hQ] with S hs
  intro P W B χ T A C h e O hn ih R
  exact hs B h e O hn (SmallerUnipotentComparison.of_strict B ih)
    (R.parameters hn ih) (R.assignments hn ih)

end SourceParameters
end MeasuredOrbit
end Langlands.Stabilization.Geometric.Descent

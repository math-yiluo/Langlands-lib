import Langlands.Endoscopy.Classification.LateCMSelected
import Langlands.Endoscopy.Classification.LateCMBase

/-! # Simultaneous rank-one lifts of both signs -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Automorphic Langlands.Global Langlands.Shimura
open Global.AdelicFunctoriality Global.CMHalfWeight
open NumberField (IsTotallyReal IsTotallyComplex)

universe i k

/-- At the distinguished places the lower restriction is trivial for positive sign
and has the quadratic local norm kernel for negative sign. -/
def Late.CMRestrictionAt {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (v : FinitePlace K) (w : FinitePlace E) [w.asIdeal.LiesOver v.asIdeal]
    (s : ℂˣ) (δ : (FiniteCompletion E w)ˣ →ₜ* ℂˣ) : Prop :=
  if s = 1 then ∀ x, δ (completionUnitInclusion v w x) = 1
  else ∀ x, δ (completionUnitInclusion v w x) = 1 ↔
    ∃ y : (FiniteCompletion E w)ˣ, Units.map (Algebra.norm (FiniteCompletion K v)) y = x

open Late in
/-- Realize selected slots without global compatibility inputs, provided the finite
prescriptions cover ramification in the quadratic extension and pass the local tests. -/
def LateCMSignedStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] [CompactSpace (AdeleQuotient E)]
    (u : FinitePlace K) (S : Finset (FinitePlace K)) {I : Type i} [Fintype I]
    (m : I → ℕ+) (s : I → ℂˣ), (∀ j, s j ^ 2 = 1) →
    ∀ P : Places K E u S (∑ j, (m j).val) I,
    ∃ (η : HeckeCharacter K)
      (ρ : ∀ v : P.V, (Σ j, Fin (m j).val) → (FiniteCompletion E (P.w v))ˣ →ₜ* ℂˣ),
      η.HasNormKernel E ∧ (∀ v : P.V, letI := P.above v
                                     CMFamilyAt v.val (P.w v) m s (ρ v)) ∧
      ∀ (J : Type k) [Fintype J] (b : J → Σ j, Fin (m j).val)
        (T : Finset (FinitePlace K)), Disjoint T P.V →
      (∀ p ∉ T, ∃ q : FinitePlacesAbove E p, Algebra.IsUnramifiedAt (𝓞 K) q.val.asIdeal) →
      ∀ (t : ∀ p : T, FinitePlacesAbove E p.val), (∀ p (q : FinitePlacesAbove E p.val), q = t p) →
      ∀ δ : J → ∀ p : T, (FiniteCompletion E (t p).val)ˣ →ₜ* ℂˣ,
      (∀ j (p : T), CMRestrictionAt p.val (t p).val (s (b j).1) (δ j p)) →
      CMRealizes P.w t (fun j v => ρ v (b j)) δ (fun j => if s (b j).1 = 1 then 1 else η)

end Langlands.Endoscopy.Classification

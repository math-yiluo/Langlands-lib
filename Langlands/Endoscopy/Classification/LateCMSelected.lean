import Langlands.Endoscopy.Classification.LateCMFamily
import Langlands.Endoscopy.Classification.LateCMSystem

/-! # Globalizing selected lines in a common auxiliary family -/

noncomputable section
set_option autoImplicit false
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Automorphic Langlands.Global Langlands.Shimura Langlands.LocalFactor.Archimedean
open Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity Global.CompletionPadic
open NumberField (IsTotallyReal IsTotallyComplex)

universe i k
namespace Late

/-- Rank-one parents with prescribed components at the distinguished finite set and
at the selected slots, base restrictions, and ordered gaps at all complex places. -/
def CMRealizes {K E : Type} [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] [CompactSpace (AdeleQuotient E)]
    {V T : Finset (FinitePlace K)} (w : V → FinitePlace E)
    (t : ∀ p : T, FinitePlacesAbove E p.val) {J : Type k}
    (ρ : J → ∀ v : V, (FiniteCompletion E (w v))ˣ →ₜ* ℂˣ)
    (δ : J → ∀ p : T, (FiniteCompletion E (t p).val)ˣ →ₜ* ℂˣ)
    (η : J → HeckeCharacter K) : Prop :=
  let c := (cmConjugation K E).toRingEquiv
  ∀ (B : ℕ) (a : InfinitePlace E → J → ℕ), (∀ v, Function.Injective (a v)) →
  ∃ (χ : J → HeckeCharacter E) (μ : J → GlobalPacket.FixedClass c 1),
    Function.Injective μ ∧
    (∀ j, CMLine (χ j) (μ j) ∧ HeckeCharacter.comap c (χ j) = (χ j)⁻¹ ∧
      (∀ y : IdeleClasses K, χ j (ideleClassInclusion (L := E) y) = η j y) ∧
      (∀ p : T, (χ j).finiteComponent (t p).val = δ j p) ∧
      (∀ v : V, (χ j).finiteComponent (w v) = ρ j v) ∧
      ∀ q : FinitePlace E, (∀ p : T, q ≠ (t p).val) → (∀ v : V, q ≠ w v) →
        (χ j).IsUnramifiedAt q) ∧
    ∀ v : {x : InfinitePlace E // x.IsComplex}, ∀ j (d : ComplexCharacterData),
      (χ j).HasComplexPlaceParameter v d →
      d.exponent = 0 ∧ (B : ℤ) < d.weight ∧
      ∀ l (e : ComplexCharacterData), (χ l).HasComplexPlaceParameter v e →
        a v.val j < a v.val l → d.weight + B < e.weight

end Late

open Late in
/-- Choose the entire tame family first. Realize any selected positive lines over
trivial lower data and any signs over compatible lower data. -/
def LateCMSelectedStatement : Prop :=
  ∀ (K E : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [Field E] [NumberField E] [IsTotallyComplex E] [Algebra K E]
    [Algebra.IsQuadraticExtension K E] [CompactSpace (AdeleQuotient E)]
    (u : FinitePlace K) (S : Finset (FinitePlace K)) {I : Type i} [Fintype I]
    (m : I → ℕ+) (s : I → ℂˣ), (∀ j, s j ^ 2 = 1) →
    ∀ P : Places K E u S (∑ j, (m j).val) I,
    ∃ ρ : ∀ v : P.V, (Σ j, Fin (m j).val) → (FiniteCompletion E (P.w v))ˣ →ₜ* ℂˣ,
      (∀ v : P.V, letI := P.above v
                  CMFamilyAt v.val (P.w v) m s (ρ v)) ∧
      ∀ (J : Type k) [Fintype J] (b : J → Σ j, Fin (m j).val)
        (T : Finset (FinitePlace K)), Disjoint T P.V →
      ∀ (t : ∀ p : T, FinitePlacesAbove E p.val), (∀ p (q : FinitePlacesAbove E p.val), q = t p) →
      ∀ δ : J → ∀ p : T, (FiniteCompletion E (t p).val)ˣ →ₜ* ℂˣ,
      let R := CMRealizes P.w t (fun j v => ρ v (b j)) δ
      ((∀ j, s (b j).1 = 1) →
        (∀ j (p : T) x, δ j p (completionUnitInclusion p.val (t p).val x) = 1) →
        R (fun _ => 1)) ∧
      ∀ (η : J → HeckeCharacter K) (γ : J → (InfiniteAdeles E)ˣ →ₜ* ℂˣ),
        (∀ j, (η j).IsTrivialOnNorm E) → (∀ j, ∀ p ∉ T ∪ P.V, (η j).IsUnramifiedAt p) →
        (∀ j (p : T) x, δ j p (completionUnitInclusion p.val (t p).val x) =
          (η j).finiteComponent p.val x) →
        (∀ j (v : P.V) x, (η j).finiteComponent v.val x =
          if Even ((padicField v.val).canonicalTopologicalData.orderHom x).toAdd then 1
          else s (b j).1) →
        (∀ j (x : Ideles K), γ j (infinityProjection (ideleInclusion (L := E) x)) =
          (η j).atInfinity (infinityProjection x)) → R η

end Langlands.Endoscopy.Classification

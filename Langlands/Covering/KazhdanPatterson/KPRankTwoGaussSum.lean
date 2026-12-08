import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover
import Langlands.Global.AdelicCoordinateInclusions
import Langlands.Global.Factors.HeckeDivisor
import Mathlib.RingTheory.DedekindDomain.SInteger

/-! # The restricted Legendre symbol and Gauss sum of §II.3 -/

noncomputable section

open Langlands.Global Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation (finiteAdditiveInclusion infiniteAdditiveInclusion)
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K]
variable {n : ℕ} [NeZero n]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- The restricted symbol `(d/c)_𝔄` of Kazhdan and Patterson, p. 131.
    For `S = S(𝔄)` and relatively prime `S`-integers `c,d`, multiply the
    source Hilbert symbols `(c,d)ᵥ` over the primes dividing `c` outside `S`. -/
def kpRestrictedLegendreSymbol (hζ : (primitiveRoots n K).Nonempty)
    (S : Finset (FinitePlace K)) (c d : Kˣ) : rootsOfUnity n K := by
  classical
  exact ∏ v ∈ (principalDivisor c).support.filter (fun v => v ∉ S ∧ 0 < principalDivisor c v),
    WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)
      (Units.map (algebraMap K (KTheory.placeCompletion K (.inl v))).toMonoidHom c)
      (Units.map (algebraMap K (KTheory.placeCompletion K (.inl v))).toMonoidHom d)

/-- A set of representatives for the units modulo `c` that satisfies the
    additive conductor bound at every place in `S`, as on p. 131. -/
def IsKPRestrictedGaussRepresentativeSet (ψ : AddChar (Adeles K) Circle)
    (S : Finset (FinitePlace K)) (X : K) (c : R[S]) (T : Finset R[S]) : Prop :=
  Set.BijOn (Ideal.Quotient.mk (Ideal.span {c})) (T : Set R[S])
    {a : R[S] ⧸ Ideal.span {c} | IsUnit a} ∧
  ∀ d ∈ T, ∀ v ∈ S, ∀ y : v.adicCompletionIntegers K,
    ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) (X * (d : K) / (c : K)) * y)) = 1

/-- The finite evaluation on the supplied set `T`. On the representatives of
    p. 131 this gives `g_𝔄(ε,X,c)` for `X` an `S`-integer and `ψ = e₀`, the
    continuous nontrivial additive character trivial on diagonal `K` with
    conductor `𝒪ᵥ` at each finite `v` outside `S`.
    At a zero representative of the unit quotient for a unit modulus,
    the restricted-symbol factor is the empty product. -/
def kpRestrictedGaussSum (hζ : (primitiveRoots n K).Nonempty)
    (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (S : Finset (FinitePlace K)) (X : K) (c : R[S]) (hc : c ≠ 0) (T : Finset R[S]) : ℂ := by
  classical
  let cUnit := Units.mk0 (c : K) (fun h => hc (Subtype.ext h))
  exact ∑ d ∈ T,
    (if hd : (d : K) = 0 then 1
      else ((ε (kpRestrictedLegendreSymbol hζ S cUnit (Units.mk0 (d : K) hd)) : ℂˣ) : ℂ)) *
    ∏ v : InfinitePlace K,
      (ψ (infiniteAdditiveInclusion K v
        (algebraMap K (InfiniteCompletion K v) (X * (d : K) / (c : K)))) : ℂ)

end Langlands.KazhdanPatterson

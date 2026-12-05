import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.GroupScheme.Rational.ChevalleySteinbergSystem
import Langlands.FieldTheory.HenselianSeparableIntegerAddValuation

/-! # Root values of a quasi-split Chevalley point in Chevalley–Steinberg coordinates -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison Langlands.FieldTheory

namespace Langlands.Geometry.Building

/-- KP Construction 6.1.17 for the unadjusted Chevalley point `o` of a Galois-compatible pinning
`P` whose torus is a closed subgroup representing the centralizer of the maximal split torus.
For every Chevalley–Steinberg system `x` refining the weak Chevalley system of the pinning, the
root functions of `o` are given by the coordinates of `x`:
* if the relative root `a` is of type R1 with lift `α`, the rational point whose image over `K`
  is the product of the Galois conjugates `σ(x_α(t))`, over representatives `σ` of the Galois
  conjugates of `α`, of a nonzero `t` in the field of definition of `α` has value `ω(t)` at `a`;
* if `a` is multipliable with distinct lifts `α`, `α'` whose sum `δ` is a root, the rational
  point whose image is the product of the conjugates `σ(x_{α'}(u') x_α(u) x_δ(v))` over
  representatives `σ` of the conjugates of `δ` has value `ω(v)/2` at `a`;
* the rational point whose image is the product of the conjugates `σ(x_δ(v))`, for `v ≠ 0`, has
  value `ω(v)` at `2a`.
Here `ω` is the prolongation to `K` of the valuation of `k`. -/
def QuasiSplitChevalleySteinbergValuationStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion),
    let o := B.chevalleyPoint hv hH P hj hjc
    let ω : K → WithTop ℝ := henselianSeparableAddValuation v hH K
    -- the root with index `α` restricts to the character `a` of the maximal split torus
    let IsLift : P.pinning.rootIndex → characterLattice B.S → Prop := fun α a =>
      (CommGroupScheme.baseChange (algebraBaseMap k K)).map
          (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) ≫
        characterLattice.congr P.torusIso (P.pinning.rootDatum.root α) =
      characterLattice.baseChange (algebraBaseMap k K) B.S a
    -- `l` contains exactly one Galois element carrying `α` to each of its Galois conjugates
    let IsConjugateList : List (K ≃ₐ[k] K) → P.pinning.rootIndex → Prop := fun l α =>
      (∀ σ : K ≃ₐ[k] K, ∃ τ ∈ l, ∀ β, P.IsGaloisImage σ α β ↔ P.IsGaloisImage τ α β) ∧
      l.Pairwise (fun σ τ => ∀ β, P.IsGaloisImage σ α β → ¬ P.IsGaloisImage τ α β)
    ∀ x : ∀ α : P.pinning.rootIndex, P.pinning.RootParametrization α,
      P.IsChevalleySteinbergSystem x → P.RefinesPinning x →
      -- type R1
      (∀ (a : characterLattice B.S) (α : P.pinning.rootIndex), IsLift α a →
        2 • a ∉ relativeRoots B.i → (∀ c ∈ relativeRoots B.i, 2 • c ≠ a) →
        ∀ t : K, t ≠ 0 → (∀ σ : K ≃ₐ[k] K, P.IsGaloisImage σ α α → σ t = t) →
        ∀ l : List (K ≃ₐ[k] K), IsConjugateList l α →
        ∀ g : rationalPoints G,
          rationalExtend k K G g =
            (l.map fun σ => rationalConjugate k K G σ ((x α).rationalPoint t)).prod →
          o.val a g = ω t) ∧
      -- type R2
      ∀ (a : characterLattice B.S) (α α' δ : P.pinning.rootIndex), IsLift α a → IsLift α' a →
        α ≠ α' →
        P.pinning.rootDatum.root δ = P.pinning.rootDatum.root α + P.pinning.rootDatum.root α' →
        ∀ l : List (K ≃ₐ[k] K), IsConjugateList l δ →
        (∀ (s s' t : K) (g : rationalPoints G),
          rationalExtend k K G g =
            (l.map fun σ => rationalConjugate k K G σ
              ((x α').rationalPoint s' * (x α).rationalPoint s * (x δ).rationalPoint t)).prod →
          ∀ r : ℝ, ((r : WithTop ℝ) ≤ o.val a g ↔ ((2 * r : ℝ) : WithTop ℝ) ≤ ω t)) ∧
        ∀ t : K, t ≠ 0 → ∀ g : rationalPoints G,
          rationalExtend k K G g =
            (l.map fun σ => rationalConjugate k K G σ ((x δ).rationalPoint t)).prod →
          o.val (2 • a) g = ω t

end Langlands.Geometry.Building

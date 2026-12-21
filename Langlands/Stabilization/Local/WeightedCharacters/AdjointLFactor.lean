import Langlands.Stabilization.Local.WeightedCharacters.AdjointWeight
import Langlands.LocalFactor.Euler.Definitions
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Unramified adjoint Euler polynomials and partial L-functions -/

noncomputable section
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.LocalFactor
open Filter _root_.Polynomial
open scoped _root_.Topology

universe u v

/-- The Euler denominator of a family of Frobenius matrices acting on `V`.
The local factor is its reciprocal at the spectral parameter. -/
def adjointEuler {n : ℕ} {ι : Type v} (V : Submodule ℂ (Mat n)) (g : ι → ComplexGL n)
    (h : ∀ i, ∀ X ∈ V, matrixAd (g i) X ∈ V) (i : ι) : ℂ[X] :=
  eulerPolynomial ((matrixAd (g i)).restrict (h i))

/-- `L` is a meromorphic continuation of the nonvanishing Euler product with
local denominators `p i` and residue cardinalities `N i` outside the omitted places. -/
def HasPartialL {ι : Type v} (N : ι → ℕ) (p : ι → ℂ[X]) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ᶠ a : ℝ in atTop, ∀ s : ℂ, a < s.re →
    (∀ i, (p i).eval ((N i : ℂ) ^ (-s)) ≠ 0) ∧ L s ≠ 0 ∧
    HasProd (fun i => ((p i).eval ((N i : ℂ) ^ (-s)))⁻¹) (L s)

/-- Mœglin–Waldspurger X.4.1, p. 1177, factorization for a transfer from an
endoscopic Levi. The right-hand partial L-functions are the induction inputs.
The identity of continuations is expressed on punctured neighborhoods. -/
def AdjointLFactorizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {R : TwistedMatrixLGroup W} {b : W → ComplexGL R.n}
    (E : EndoscopicDatum R b) (G : Subgroup (ComplexGL R.n)),
    R.dual ≤ G → R.twist ∈ Subgroup.normalizer (G : Set _) →
    ∀ (α : twistFixed R →* ℂˣ), Function.Surjective α →
    ∀ {ι : Type v} (N : ι → ℕ), (∀ i, 1 < N i) →
    ∀ (x : ι → ComplexGL R.n × W), (∀ i, x i ∈ E.group) →
    (∀ i, (x i).1 ∈ Subgroup.normalizer (G : Set _)) →
    (∀ i, E.cocycle (x i).2 ∈ Subgroup.centralizer (G : Set _)) →
    let V := adjointWeight G (twistFixed R) α
    let P := adjointPiece G (twistFixed R) α E.s
    let g := fun i => (x i).1
    ∃ (h : ∀ i, ∀ X ∈ V, matrixAd (g i) X ∈ V)
      (k : ∀ q i, ∀ X ∈ P q, matrixAd (g i) X ∈ P q)
      (S : Finset (twistFixed R ⧸ α.ker)),
      (∀ q, q ∈ S ↔ P q ≠ ⊥) ∧
      (∀ i, adjointEuler V g h i = ∏ q ∈ S, adjointEuler (P q) g (k q) i) ∧
      ∀ (L : (twistFixed R ⧸ α.ker) → ℂ → ℂ),
        (∀ q ∈ S, HasPartialL N (adjointEuler (P q) g (k q)) (L q)) →
        HasPartialL N (adjointEuler V g h) (∏ q ∈ S, L q) ∧
        ∀ F, HasPartialL N (adjointEuler V g h) F →
          ∀ s : ℂ, F =ᶠ[𝓝[≠] s] (∏ q ∈ S, L q)

end Langlands.Stabilization.Local.WeightedCharacters

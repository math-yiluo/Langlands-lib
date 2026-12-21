import Langlands.Endoscopy.CoTempered.MixedTail
import Langlands.Endoscopy.ECR.NegativeExtraction
import Langlands.Endoscopy.ECR.AubertDerivative

/-! # The Jacquet coefficient of an ordered string with a specified tail -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Classification.LeftCuspidalDerivative Langlands.MoeglinWaldspurger.Derivation
open SmoothRep Langlands.Endoscopy.Classification ECR ECR.NegativeExtraction MixedEndpoint MixedTail
universe u v w
namespace JacquetWord
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ)

/-- The factors at offsets `z-1, …, z-s`, in that order, acting on `D`. -/
def higher {n : ℕ} (D : GLObject.{u,v} F T n) :
    ℤ → (s : ℕ) → GLObject.{u,v} F T (powerRank ρ.rank s n)
  | _, 0 => D
  | z, s+1 => powerProduct F T (cuspRep F T ρ x (z-1)) 1 (higher D (z-1) s)

/-- Adjoin the `k` copies at the initial offset. -/
def product {n : ℕ} (D : GLObject.{u,v} F T n) (z : ℤ) (k s : ℕ) :
    GLObject.{u,v} F T (powerRank ρ.rank k (powerRank ρ.rank s n)) :=
  powerProduct F T (cuspRep F T ρ x z) k (higher F T ρ x D z s)

/-- The negative word and, under Aubert exchange, its positive counterpart. -/
def applyWord {U : Type w} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (d k s : ℕ) :
    Module.End ℕ (U →₀ ℕ) := rise N d s * N d ^ k

end JacquetWord
open JacquetWord

/-- An embedding with a fixed irreducible tail gives a nonzero Jacquet coefficient
at precisely that tail, before and after Aubert exchange. -/
def JacquetWordStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {U : Type w}
    (G : ℕ → LocalGroup.{u}) [∀ n, NonarchimedeanGroup (G n).X]
    (L : Line F T ρ x G U) (b : ℕ) (N : ℕ → Module.End ℕ (U →₀ ℕ))
    (d k s : ℕ) (z : ℤ) {n : ℕ} (D : GLObject.{u,v} F T n)
    (π : GroupObject.{u,v} G (powerRank ρ.rank k (powerRank ρ.rank s n)))
    (hπ : π.IsIrreducible) (hτ : (L.induce n D).IsIrreducible),
    2 ≤ d → 2 * (x + (z : ℝ)) + (d : ℝ) = 1 →
    powerRank ρ.rank k (powerRank ρ.rank s n) ≤ b → (letI := T.topology; D.HasFiniteLength) →
    L.Reads b N (fun e => d ≤ e ∧ e ≤ d+2*s ∧ e % 2 = d % 2) →
    IsSubrepresentation π (L.induce _ (product F T ρ x D z k s)) →
    let a := L.name _ (irreducibleIsoClass π hπ)
    let t := L.name n (irreducibleIsoClass _ hτ)
    applyWord N d k s (atom a) t ≠ 0 ∧
    ∀ (A : Equiv.Perm U) (J : ℕ → Module.End ℕ (U →₀ ℕ)),
      (∀ e, d ≤ e → e ≤ d+2*s → e % 2 = d % 2 → AubertDerivative A (N e) (J e)) →
      applyWord J d k s (atom (A a)) (A t) ≠ 0

#check JacquetWordStatement
end Langlands.Endoscopy.CoTempered

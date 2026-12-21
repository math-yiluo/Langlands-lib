import Langlands.Endoscopy.CoTempered.JacquetWord

/-! # Exact Jacquet multiplicity at the non-tempered mixed head -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet MixedTail MixedEndpoint ECR
open scoped Classical
universe w v a i o r g₀ r₀ g f
namespace MixedString

variable {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
  (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p)

/-- Tempered labels with the original multiplicities above the last length
processed. Only the remaining lengths on the chosen line are tested. -/
def Remainder (j : ℕ) (u : X.U) : Prop :=
  ∃ ξ, X.code ξ = u ∧ ∀ e, C.d + 2*j < e → e ≤ C.t → e % 2 = C.d % 2 →
    (X.param ξ).count (C.ρ,e) = 1

/-- The other constituents of the first standard module have tempered
labels with the same higher blocks. The higher lengths have the full
derivative comparison and the Jacquet bound at multiplicity one. -/
structure Data (σ : X.Rep) (L : Module.End ℕ (X.U →₀ ℕ))
    (D : MixedTail.Data.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L) : Prop where
  other : ∀ π h (z : Classification.LocalGroup.Irr.{g,f} D.G),
    z.val = (D.standard π h).label →
    ∀ u, L (atom (X.code π)) u ≠ 0 → u ≠ D.E.tgt z → Remainder X C 0 u
  higher : ∀ e, C.d < e → e ≤ C.t → e % 2 = C.d % 2 →
    (∃ G, CuspidalDerivative (X.jac C.ρ e) G) ∧
    ∀ ξ, (X.param ξ).count (C.ρ,e) = 1 →
      Nonempty (X.Top.{w,v,a,i,o,r} ξ C.ρ e) ∧ X.power C.ρ e ξ 2 = 0

end MixedString

/-- A constituent outside the tempered spectrum in the last standard
module gives the entire Jacquet word, on both sides of Aubert exchange. -/
def MixedStringStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (X : JacquetSpectrum.{w,v,a} W) (C : StarChain φ p) (σ : X.Rep)
    (L : Module.End ℕ (X.U →₀ ℕ)) (D : MixedTail.Data.{w,v,a,i,o,r,g₀,r₀,g,f} X C σ L),
    MixedString.Data X C σ L D → X.system.Criterion → X.param σ = φ → C.CaseC →
    X.system.deriv C.ρ C.d σ = none → ∀ π τ : X.Rep,
    D.even.Tail σ π → C.ascendTail X.system π = some τ →
    ∀ u, L (atom (X.code τ)) u ≠ 0 → (∀ ξ, X.code ξ ≠ u) →
    word X C σ = Finsupp.single u (C.m-1).factorial ∧
    ∀ (N : ℕ → Module.End ℕ (X.U →₀ ℕ)) (A : Equiv.Perm X.U),
      (∀ e, C.d ≤ e → e ≤ C.t → e % 2 = C.d % 2 → AubertDerivative A (N e) (X.jac C.ρ e)) →
      JacquetWord.applyWord N C.d (C.m-1) ((C.t-C.d)/2) (atom (A.symm (X.code σ))) =
        Finsupp.single (A.symm u) (C.m-1).factorial

#check MixedStringStatement
end Langlands.Endoscopy.CoTempered

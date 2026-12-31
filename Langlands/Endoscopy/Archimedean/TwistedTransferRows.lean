import Langlands.Endoscopy.Archimedean.EllipticCuspParameters
import Langlands.Endoscopy.Archimedean.LiftTwist

/-! # Continuation of transfer rows from the imaginary twists -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open SpectralChamber PW PW.Levi PW.Levi.Characters InfinitesimalBlocks

universe u v w a b c d e r l t n k

namespace InfinitesimalBlocks

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
  {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
  (j : ∀ a, (B a).LocalType → SpectralType P θ) (δ : M →ₗ[ℝ] ℂ)
  {E : Type t} [AddCommGroup E] [Module ℂ E] (Φ : E →ₗ[ℂ] Families (data (family B j)))

/-- Finite combinations of transferred traces as functions of the twist.
Each summand uses a fixed distribution and an entire parameter map. -/
def twistSpan (q : SpectralType P θ) (m : ℕ) : Submodule ℂ (Parameter m → E → ℂ) :=
  Submodule.span ℂ {F | ∃ (a : L) (x : (B a).Dist) (p : Parameter m → Parameter (B a).blocks.dim),
    Transferred.{u,v,w,a,b,c,d,e,r} (B a) δ q x ∧ Differentiable ℂ p ∧
    F = fun z => traceAt (family B j) Φ a x (p z)}

/-- The identity for each auxiliary basis vector on the imaginary axis.
The zero element of the span allows a component without a relevant Levi. -/
def ImaginaryRows {L' : Type n} {I : L' → Type k} (Q : ∀ a, PW.Data (I a))
    (q : ∀ a, I a → SpectralType P θ) (T : E →ₗ[ℂ] Families Q) : Prop :=
  ∀ a i, ∃ F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ (q a i) ((Q a).dim i),
    ∀ z : imaginary ((Q a).dim i), ∀ f, (Q a).read (T f a) i z.val = F z.val f

end InfinitesimalBlocks

/-- Every finite transfer row is entire on each test and has the transferred
trace expansion at every point. An identity for Paley–Wiener families on
imaginary twists thus gives the corresponding expansion on all twists. -/
def TwistedTransferRowsStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    {L : Type l} (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (j : ∀ a, (B a).LocalType → SpectralType P θ) (δ : M →ₗ[ℝ] ℂ)
    {E : Type t} [AddCommGroup E] [Module ℂ E] (Φ : E →ₗ[ℂ] Families (data (family B j))),
    (∀ q m, ∀ F ∈ twistSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ q m,
      (∀ f, Differentiable ℂ (fun z => F z f)) ∧
      ∀ z, F z ∈ transferSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ q) ∧
    ∀ {L' : Type n} {I : L' → Type k} (Q : ∀ a, PW.Data (I a))
      (q : ∀ a, I a → SpectralType P θ) (T : E →ₗ[ℂ] Families Q),
    ImaginaryRows.{u,v,w,a,b,c,d,e,r,l,t,n,k} B j δ Φ Q q T →
      (∀ a i, (fun z f => (Q a).read (T f a) i z) ∈
        twistSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ (q a i) ((Q a).dim i)) ∧
      ∀ y, (fun f => values Q (T f) y) ∈ transferSpan.{u,v,w,a,b,c,d,e,r,l,t} B j δ Φ (label Q q y)

end Langlands.Endoscopy.Archimedean

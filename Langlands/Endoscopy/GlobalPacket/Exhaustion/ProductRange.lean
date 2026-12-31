import Langlands.Endoscopy.GlobalPacket.Exhaustion.BlockCancellation
import Langlands.Stabilization.Global.HeckeSpectralImage

/-! # Arithmetic support of a product of two lower parameters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Classification.Late
universe u

/-- A sum of distinct fitting blocks together with any number of dual pairs.
The degree is checked separately when forming the ambient parameter. -/
def Target.InRange {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} (T : Target F N E c) (j : CuspidalEmbedding c C)
    (seed : ∀ m, FixedClass c m → ℂ) (s : FormalSum C.Class) : Prop :=
  ∃ (b : Finset (Block (FixedClass c))) (v : FormalSum C.Class),
    T.Fits seed b ∧ s = b.val.map j.block + (v + dual C v)

/-- At positive degree the arithmetic range is the union of the discrete
and proper branches. Products can reach either branch, at the prescribed radius. -/
def ProductRangeStatement : Prop :=
  BlockCancellationStatement →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C),
    (∀ ψ : LinearParameters C N, 0 < N →
      (T.InRange S.j S.seed ψ.val.val ↔ S.Admissible ψ ∨ S.Proper ψ)) ∧
    (∀ (τ : HeckeRelabel C) (j : CuspidalEmbedding c C),
      (∀ k x, τ.map k (S.j.incl k x) = j.incl k x) →
      ∀ s, T.InRange S.j S.seed s → T.InRange j S.seed (τ.act s)) ∧
    ∀ {k l : ℕ} {U : Target F k E c} {V : Target F l E c}, T.ProductTests U V →
    ∀ s r, U.InRange S.j S.seed s → V.InRange S.j S.seed r →
      T.InRange S.j S.seed (s + r) ∧
      ∀ {Z : HeckeStage F} (P : HeckeParameter Z E C N), P.Separates → P.Rigid →
      ∀ (ψ : LinearParameters C N) (t : ℝ), P.ProductBlocks t (P.c ψ) s r →
        t = P.t ψ ∧ ψ.val.val = s + r ∧ (S.Admissible ψ ∨ S.Proper ψ)

end Langlands.Endoscopy.GlobalPacket.Exhaustion

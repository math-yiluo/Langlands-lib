import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductRange
import Langlands.Stabilization.Global.HeckeSimpleForms

/-! # Arithmetic support of factored stable distributions -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3400000
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u

/-- Vanishing on symmetric tests at the parameter's own radius, after grouping
the stable coefficients by the standard transfer. -/
def StableSupport {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    (G : HeckeSimple F E C N) : Prop :=
  ∀ ψ, S.Absent ψ → ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
    G.X.component G.T.transfer.val (G.stable (G.P.t ψ)) (G.P.c ψ) f = 0

/-- The factor is supported over a lower arithmetic source whose classes
are embedded as prescribed by the direct sum. -/
def LowerStable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    {R : HeckeRanks F E C} (L : HeckeLower R N) (U : Target F L.n E c) : Prop :=
  ∃ S' : Source U C, StableSupport S' L.G ∧ S'.seed = S.seed ∧
    ∀ k x, L.τ.map k (S'.j.incl k x) = S.j.incl k x

/-- Refine the tensor decompositions of `HeckeParameter.Factors` by specifying
compatible arithmetic data for the pairs of contributing lower factors. -/
def StableFactors {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    {Z : HeckeStage F} (P : HeckeParameter Z E C N) (R : HeckeRanks F E C) (t : ℝ)
    {Y : HeckeStage F} (σ : HeckeData.Symmetries F Y.G)
    (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D) : Prop :=
  ∀ a, ∃ (J : Type) (L M : J → HeckeLower R N)
      (p : ∀ j, Y.D.symmetric σ →ₗ[ℂ]
        TensorProduct ℂ (L j).SymmetricTests (M j).SymmetricTests),
    (∀ j, (L j).n + (M j).n = N ∧
      ∀ s ∈ (L j).summands, ∀ r ∈ (M j).summands,
        P.Reads t a (fun i => P.arch s i + P.arch r i) (fun b => P.poly s b * P.poly r b)) ∧
    (∀ f : Y.D.symmetric σ, HasSum (fun j => (L j).pairing (M j) (p j f))
      (Y.component q W a ⟨f.val, f.property.1⟩)) ∧
    ∀ j, (L j).Stable → (M j).Stable →
      ∃ (U : Target F (L j).n E c) (V : Target F (M j).n E c),
        T.ProductTests U V ∧ LowerStable S (L j) U ∧ LowerStable S (M j) V

/-- An absent label receives no contribution from such products, at any
radius. At a contributing label the parameters of the two factors add up. -/
def StableFactorsStatement : Prop :=
  ProductRangeStatement.{u} → BlockCancellationStatement →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    {Z : HeckeStage F} (P : HeckeParameter Z E C N) (R : HeckeRanks F E C) (t : ℝ)
    {Y : HeckeStage F} (σ : HeckeData.Symmetries F Y.G)
    (q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D) (W : Y.U.ClassParts Y.D),
    R.Below N → P.Separates → P.Rigid → StableFactors S P R t (Y := Y) σ q W →
    P.Factors R t (Y := Y) σ q W ∧
    ∀ (ψ : LinearParameters C N) (f : Y.D.space), f.val ∈ Y.D.symmetric σ →
      (Y.component q W (P.c ψ) f ≠ 0 →
        t = P.t ψ ∧ (S.Admissible ψ ∨ S.Proper ψ) ∧
          ∃ s r, P.ProductBlocks t (P.c ψ) s r ∧ ψ.val.val = s + r) ∧
      (S.Absent ψ ∨ t ≠ P.t ψ → Y.component q W (P.c ψ) f = 0)

end Langlands.Endoscopy.GlobalPacket.Exhaustion

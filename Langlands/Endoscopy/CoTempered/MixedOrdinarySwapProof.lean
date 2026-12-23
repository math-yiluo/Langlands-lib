import Langlands.Endoscopy.CoTempered.MixedOrdinarySwap
import Langlands.Endoscopy.CoTempered.MixedArtinLabel
import Langlands.Endoscopy.CoTempered.MixedBlockLabel
import Langlands.Endoscopy.CoTempered.MixedTadicLabels
import Langlands.Representation.Classification.UnitarySpehProductDual

/-! # The ordinary Aubert image of a mixed Arthur row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open Langlands.Correspondence PadicField.TopologicalData

universe u t l

namespace MixedOperators.ArthurRow

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {σ : E.field ≃ₐ[F.Carrier] E.field} {hσ : σ * σ = 1}
    {ψW : AdditiveCharacter F E}
    {c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))}
    {n : ℕ} {d : Fin n → ℕ} {X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)}

/-- If the row labels of `X` and of the swapped family are the sums of Tadić
multisegments `a(B_i, A_i)^(ρ_i)` and `a(A_i, B_i)^(ρ_i)` for unitary `ρ_i`,
the ordinary Aubert image of the source row is the target row up to sign. -/
theorem ordinarySwap_of_rowLabels
    (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    (hasm : IsAssemblyOf _ c₀ c) (hd : ∀ j, 0 < d j)
    (src : ArthurRow.{u,t,l} σ hσ ψW c X)
    (tgt : ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
    {r : ℕ} (ρ : Fin r → (fieldData F E).CuspidalDatum.{max u l, u}) (A B : Fin r → ℕ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i) (hρ : ∀ i, CuspidalDatum.IsUnitary _ (ρ i))
    (hsrc : ∑ j, MixedOperators.rowLabel c₀ (X j) =
      ∑ i, Langlands.Classification.tadicMultisegment (ρ i) (B i) (A i) (hA i))
    (htgt : ∑ j, MixedOperators.rowLabel c₀ (swapRep (X j)) =
      ∑ i, Langlands.Classification.tadicMultisegment (ρ i) (A i) (B i) (hB i)) :
    src.OrdinarySwap tgt := by
  have hπ := src.parameter.rowLabelHead c₀ hasm hd
  have hπD := tgt.parameter.rowLabelHead c₀ hasm hd
  rw [hsrc] at hπ
  rw [htgt] at hπD
  exact Langlands.Classification.UnitarySpehProduct.alternatingOperator_tadicSum.{u, l}
    (E.asPadicField (p := p)) (fieldData F E) ρ hρ A B hA hB src.pos src.rep tgt.rep hπ hπD
    src.finite tgt.finite

end MixedOperators.ArthurRow

/-- The ordinary Aubert involution of `GL_N(E)` sends the class of a mixed Arthur
row to plus or minus the class of the row of the swapped family. -/
theorem mixedOrdinarySwap : MixedOrdinarySwapStatement.{u,t,l} := by
  intro p _ F E n d X k htemp hshape hd σ hσ ψW c hc src tgt
  obtain ⟨c₀, h₀, hasm⟩ := MixedOperators.assemblyOfFull.{u,t,l} hc
  obtain ⟨r, ρ, A, B, hA, hB, hρ, hsrc, htgt⟩ :=
    MixedOperators.rowLabels_tadic c₀ h₀ X k htemp hshape hd
  exact src.ordinarySwap_of_rowLabels c₀ hasm hd tgt ρ A B hA hB hρ hsrc htgt

end Langlands.Endoscopy.CoTempered

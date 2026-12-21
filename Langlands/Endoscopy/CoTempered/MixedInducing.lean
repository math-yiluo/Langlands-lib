import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.CoTempered.JacquetRank
import Langlands.Endoscopy.CoTempered.MixedExpansion
import Langlands.Endoscopy.Parameter.TensorBlocks
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # The smaller inducing A-parameter of case (c)

In case (c) of Lemma 7.2.3 the smaller inducing representation of §7.6 has the A-parameter
`ψ₀'`, the sum of the blocks `ρ_b ⊠ S₁ ⊠ S_l` over the tempered blocks `MixedGamma.base C`
of positive length and the mixed block `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. This file states that the
presentation `MixedKeys.Pair` of the smaller key, the block-trace presentation of its
class, and the identification of the catalog blocks `I.block (b, l, m)` with the tensor
blocks `ρ_b ⊠ S_l ⊠ S_m` together give `ψ₀'` in the common closure, its block-diagonal
presentation, and a tensor model of the swapped mixed block `ρ₁ ⊠ S_(d-1) ⊠ S₂`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l

/-- The inducing A-parameter `ψ₀'` of the smaller key of `MixedKeys.Pair`, in the Weil
coordinates of the original data carried to the smaller residual group. Its class is
the class of the smaller residual key. It is conjugate to the block-diagonal sum of the
blocks `ρ_b ⊠ S₁ ⊠ S_l` for the positive lengths `(b, l)` of `MixedGamma.base C` and the
block `ρ₁ ⊠ S₂ ⊠ S_(d-1)`. The swapped block `ρ₁ ⊠ S_(d-1) ⊠ S₂` has a model as an
A-representation. The catalog block named `(b, l, m)` by `I` is assumed to have the
character of `ρ_b ⊠ S_l ⊠ S_m` whenever `b` is the class of an original block. No parity
of the blocks is assumed. -/
def MixedInducingStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseC → ∀ (I : MixedKeys.Names c) (dual : W → W)
      (hρ : dual C.ρ = C.ρ) (hg : dual c.X.block = c.X.block)
      (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg)),
    B.Presents P.p.residual →
    ∀ (ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (c.X.dim b)),
    (∀ b (y : SL₂), (ρ b).val (1, y) = 1) →
    (∀ b, (∃ n, (b, n) ∈ c.X.φ₀) → ∀ (l m : ℕ+) w (d a : SL₂),
      Matrix.trace ((B.block P.p.residual.G P.p.residual.field_eq (I.block (b, l, m))).val
        ((w, d), a)).val =
      Matrix.trace (arthurBlock (ρ b) l m
        ((((c.T.field.atRank P.change.same).atRank P.p.same).move w, d), a))) →
    ∃ ψ₀ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
        P.p.residual.G.degree,
      (∃ ψ, aClassOf ψ = P.p.residual.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ.val ((w, d), a)).val = Matrix.trace
          (ψ₀.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w, d), a)).val) ∧
      (∃ (r : ℕ) (b : Fin r → W) (a e : Fin r → ℕ+)
        (σ : (Σ j, (Fin (c.X.dim (b j)) × Fin (a j)) × Fin (e j)) ≃ Fin P.p.residual.G.degree)
        (g : ComplexGL P.p.residual.G.degree),
        (∀ t, (g : Matrix (Fin P.p.residual.G.degree) (Fin P.p.residual.G.degree) ℂ) *
            (ψ₀.val t).val =
          Matrix.reindex σ σ
            (Matrix.blockDiagonal' fun j => arthurBlock (ρ (b j)) (a j) (e j) t) *
            (g : Matrix (Fin P.p.residual.G.degree) (Fin P.p.residual.G.degree) ℂ)) ∧
        Finset.univ.val.map (fun j => (b j, (a j : ℕ), (e j : ℕ))) =
          ((MixedGamma.base C).filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) +
            {(C.ρ, 2, C.d - 1)}) ∧
      ∃ (n : ℕ) (A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n),
        SimConj (fun t => (A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2)

end Langlands.Endoscopy.CoTempered

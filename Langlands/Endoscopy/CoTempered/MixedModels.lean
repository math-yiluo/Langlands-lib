import Langlands.Endoscopy.CoTempered.MixedMember
import Langlands.Endoscopy.CoTempered.MixedExpansion
import Langlands.Endoscopy.CoTempered.StarShape
import Langlands.Endoscopy.Parameter.SimConjCancel
import Langlands.Endoscopy.Parameter.TensorBlocks

/-! # Tensor presentations for the smaller data of case (c)

In case (c) of Lemma 7.2.3 the smaller inducing data of §7.6 carry the A-parameter `ψ₀'`,
the dual of the tempered blocks `MixedGamma.base C` plus the mixed block
`ρ₁ ⊠ S₂ ⊠ S_(d-1)`, and the L-parameter `φ_{π₀'}` on the ordinary blocks `Δ`. This file
states that the presentations of the original data, of `ψ₀'`, of `φ_{π₀'}` and of a
tensor model of the mixed block on the hatted side together form `MixedGamma.Models`
for every `StarData` whose factors are those of the smaller induction. No parity of the
blocks is assumed. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedReplacement
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s y z

/-- The tensor presentations `MixedGamma.Models` of case (c) for the smaller data of a
one-block induction, from presentations of the original data and of the smaller
parameters in one family of Weil models. The infinitesimal parameters of `ψ₀'` and
`φ_{π₀'}` are conjugate because those of `ψ₀` and `φ_{π₀}` are. -/
def MixedModelsStatement : Prop :=
  SimConjCancelStatement.{u,0} → DirectSumLStatement.{u} →
  StarShapeStatement.{u,g,r,i,o,w,t,v,k} →
  MixedStandardStatement.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseC → ∀ {x : Key K} (p : B.Presentation x) (N : p.Counts) (d : (B.packet p.residual).Occ)
    (I : MixedMember.Input.{u,g,r,i,o,w,t,v,k,a,l,s,y,z} c C p N d) (D' : StarData.{u,g,r,i,o}),
    D'.factors = I.factors →
    B.Presents c.pres.residual →
    I.dim = c.X.dim →
    (∀ b (y : SL₂), (I.ρ b).val (1, y) = 1) →
    (∀ j w, Matrix.trace ((I.ρ (c.blocks.label j)).val (w, 1)).val =
      Matrix.trace ((c.blocks.block j).φ.val (w, 1)).val) →
    JacquetGamma.Infinitesimal c.X.D.factors →
  ∀ τ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) c.X.D.factors.h,
    (∀ y : SL₂, τ.val (1, y) = 1) →
    InitialGLShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep c.X.D.factors.conjugateGL) τ c.X.D.factors.b →
    (∀ H : JacquetGamma.Family c.X.D.factors c.X.φ₀ (MixedGamma.extendC C I.Δ),
      H.τ = τ → H.m = I.dim → HEq H.ρ I.ρ → JacquetGamma.Line H c.X.block C.ρ) →
    (∃ (r : ℕ) (b : Fin r → W) (a e : Fin r → ℕ+)
      (σ : (Σ j, (Fin (I.dim (b j)) × Fin (a j)) × Fin (e j)) ≃ Fin p.residual.G.degree)
      (g : ComplexGL p.residual.G.degree),
      (∀ t, (g : Matrix (Fin p.residual.G.degree) (Fin p.residual.G.degree) ℂ) * (I.ψ.val t).val =
        Matrix.reindex σ σ
          (Matrix.blockDiagonal' fun j => arthurBlock (I.ρ (b j)) (a j) (e j) t) *
          (g : Matrix (Fin p.residual.G.degree) (Fin p.residual.G.degree) ℂ)) ∧
      Finset.univ.val.map (fun j => (b j, (a j : ℕ), (e j : ℕ))) =
        ((MixedGamma.base C).filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) +
          {(C.ρ, 2, C.d - 1)}) →
  ∀ {n : ℕ} (A : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n),
    SimConj (fun t => (A.val t).val) (arthurBlock (I.ρ C.ρ) (C.d - 1).toPNat' 2) →
    ∃ M : MixedGamma.Models.{u,g,r,i,o,w} c.X C D', M.Δ = I.Δ ∧ M.k = n ∧ HEq M.A A

end Langlands.Endoscopy.CoTempered

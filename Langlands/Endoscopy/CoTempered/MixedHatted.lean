import Langlands.Endoscopy.CoTempered.MixedSplit
import Langlands.Endoscopy.CoTempered.MixedShift
import Langlands.Endoscopy.CoTempered.MixedExpansion
import Langlands.Endoscopy.CoTempered.StarRealization
import Langlands.Endoscopy.CoTempered.StarTensor
import Langlands.Endoscopy.Parameter.TensorBlocks
import Langlands.Endoscopy.Parameter.BlockConjugacy

/-! # The hatted auxiliary family of AGIKMS Lemma 7.6.2 at the same type

In case (c) of Lemma 7.2.3 the hatted smaller parameter is
`ψ̂' = φ_GL ⊕ φ_{σ₀'} ⊕ ρ₁ ⊠ S_(d-1) ⊠ S₂ ⊕ ᶜφ_GL^∨`. Its blocks are realized by the
swapped blocks of the original good-parity realization, by the swapped GL block and by
a mixed block given in tensor coordinates over a Weil model of `ρ₁`. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne MixedReplacement
open scoped Classical

universe u g r i o w t v k

/-- The same-type hatted family of Lemma 7.6.2 and the presentations of the mixed block
and of the smaller A-parameter used in the gamma expansion of case (c), from the original
good-parity blocks, Weil models and a tensor model of the mixed block. -/
def MixedHattedStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀),
    C.CaseC →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {T : StarKeyData X.D B p} (R : StarCaseRealization X T) (ε : ℂ),
    (∀ j, HasParity X.D.factors.action (R.block j).A.val ε) →
    HasParity X.D.factors.action X.D.factors.gl.val ε →
  ∀ {m : W → ℕ} (ρ : ∀ b, LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) (m b)),
    (∀ b (y : SL₂), (ρ b).val (1, y) = 1) →
    matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) (ρ C.ρ)) =
      {R.basis C.ρ} →
  ∀ {n : ℕ} (A : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n),
    SimConj (fun t => (A.val t).val) (arthurBlock (ρ C.ρ) (C.d - 1).toPNat' 2) →
    InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep (diagonalA A)) ρ
      (initialStrings ({(C.ρ, C.d)} + {(C.ρ, C.d - 2)})) ∧
    InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep (swapRep A)) ρ
      (MixedGamma.mixedStrings C.ρ (C.d - 1)) ∧
    (∀ {n' r : ℕ} (ψ : ARep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) n')
      (b : Fin r → W) (a c : Fin r → ℕ+)
      (e : (Σ i, (Fin (m (b i)) × Fin (a i)) × Fin (c i)) ≃ Fin n') (g : ComplexGL n'),
      (∀ t, (g : Matrix (Fin n') (Fin n') ℂ) * (ψ.val t).val =
        Matrix.reindex e e (Matrix.blockDiagonal' fun i => arthurBlock (ρ (b i)) (a i) (c i) t) *
          (g : Matrix (Fin n') (Fin n') ℂ)) →
      Finset.univ.val.map (fun i => (b i, (a i : ℕ), (c i : ℕ))) =
        ((MixedGamma.base C).filter fun z => 0 < z.2).map (fun z => (z.1, 1, z.2)) +
          {(C.ρ, 2, C.d - 1)} →
      InitialFamilyShape X.D.factors.F X.D.factors.E (associatedArtinRep ψ) ρ
        (initialStrings (MixedGamma.base C) + MixedGamma.mixedStrings C.ρ (C.d - 1))) ∧
    ∀ (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual X.block = X.block),
    ∃ (Y : MixedSplit.Family X.D.factors.lift A (swapRep X.D.factors.gl))
      (z : Fin (Y.m + 1) → W × ℕ+ × ℕ+),
      Nonempty (MixedRank.Diagonal X.D.factors.lift Y.X
        (MixedShift.replacement X C dual hρ hg).blocks) ∧
      Finset.univ.val.map z = (MixedShift.replacement X C dual hρ hg).ambient ∧
      (∀ j, 0 < Y.d j) ∧
      ∀ j, ∃ (h : ℕ) (τ : LRep nonarchimedean (weilSubgroup X.D.factors.F X.D.factors.E) h),
        (∀ y : SL₂, τ.val (1, y) = 1) ∧
        matrixConstituents (wdWeil (artinNorm X.D.factors.F X.D.factors.E) τ) =
          {R.basis (z j).1} ∧
        SimConj (fun t => ((Y.X j).val t).val) (arthurBlock τ (z j).2.1 (z j).2.2)

end Langlands.Endoscopy.CoTempered

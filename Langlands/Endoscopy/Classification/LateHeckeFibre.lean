import Langlands.Endoscopy.GlobalPacket.Blocks
import Langlands.Stabilization.Global.HeckeInduction
import Langlands.Stabilization.Global.HeckeFibre

/-! # The ordinary discrete trace and endoscopic sum on global packet blocks -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket

universe u w i v

namespace Late
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]

/-- Place the fixed cuspidal classes inside the ambient GL label system. -/
structure CuspidalEmbedding (c : K ≃+* K) (A : CuspidalData.{v}) where
  incl : ∀ m, FixedClass c m ↪ A.Class m
  fixed : ∀ m π, A.dual m (incl m π) = incl m π

namespace CuspidalEmbedding
variable {c : K ≃+* K} {A : CuspidalData.{v}} (j : CuspidalEmbedding c A)

/-- Change the embedding by a rankwise relabelling commuting with duality. -/
def relabel (τ : HeckeRelabel A) : CuspidalEmbedding c A where
  incl m := (j.incl m).trans (τ.map m).toEmbedding
  fixed m π := (τ.duality m (j.incl m π)).symm.trans (congrArg (τ.map m) (j.fixed m π))

def block (b : Block (FixedClass c)) : Block A.Class := ⟨b.m, j.incl b.m b.label, b.n⟩

variable (s : Blocks c)

theorem block_fixed (b : Block (FixedClass c)) : dualBlock A (j.block b) = j.block b := by
  simp only [dualBlock, block, j.fixed]

/-- The linear parameter at which to evaluate the Hecke comparison. -/
def parameter {N : ℕ} (hd : degree s.sum = N) : LinearParameters A N :=
  ⟨⟨s.sum.map j.block, by
      unfold degree
      rw [Multiset.map_map]
      exact hd⟩, by
    change (s.sum.map j.block).map (dualBlock A) = s.sum.map j.block
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun b _ => j.block_fixed b)⟩

end CuspidalEmbedding

variable {F : Type} [Field F] [NumberField F] [Algebra F K]
    {A : CuspidalData.{v}} {N : ℕ} {Z X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]

/-- The same global form is a trace on the discrete space, its multiplicity
expansion, and the weighted sum of stable contributions at a matching level. -/
structure Evaluation (P : HeckeParameter Z K A N) (D : HeckeDiscrete X)
    {E : Type i} (B : HeckeSystem X E) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
    (C : ℝ → X.U.ClassParts X.D) (C' : ℝ → B.Classes)
    (ψ : LinearParameters A N) : Prop where
  trace : D.IsTrace q (P.t ψ) (P.c ψ) (P.form q C ψ)
  copies : ∀ a : D.parts q (P.t ψ) (P.c ψ), 0 < D.mult a.val ∧
    (∀ f, IsTraceClass (D.copyOp a.val f)) ∧ ∀ σ, ∃ π, D.Realizes a.val σ π
  spectral : ∀ f, HasSum (fun a : D.parts q (P.t ψ) (P.c ψ) =>
    (D.mult a.val : ℂ) * D.character a.val f) (P.form q C ψ f)
  level : ∀ S, X.V ⊆ S → ∀ (f : X.Level S) (g : B.Tests), B.Matching S f g →
    HasSum (fun a : D.parts q (P.t ψ) (P.c ψ) =>
      (D.mult a.val : ℂ) * D.character a.val (includeLevel f))
      (∑ e ∈ B.active S, B.iota e * B.contribution P q C' ψ e (g e))

end Late

set_option maxHeartbeats 1000000 in
/-- The elliptic block sum gives the ordinary discrete comparison whenever
the preliminary stabilization and the lower-degree and Levi inputs hold. -/
def LateHeckeFibreStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] [Algebra F K] {A : CuspidalData.{v}}
    {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A), R.Below N → P.Separates → Function.Injective P.c →
    ∀ (X : HeckeStage F) [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
      {E : Type i} (B : HeckeSystem X E) (I : ℝ → X.D.space →ₗ[ℂ] ℂ)
      (U : ℝ → X.U.LevelParts X.D) (L : ℝ → B.Forms), B.Stabilizes I U L →
    ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] [Subsingleton V] {κ : Type w} (H : HeckeLevi X V κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
    ∀ (D : HeckeDiscrete X), D.CommonNorms →
      (∀ S h, (D.level S h).Characters D.reductive) →
      (∀ S h, (D.level S h).Full D.reductive) →
    ∀ {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom},
      CountedDiscreteSpectrum hs
        (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
      ∃ C U' C', B.Expansions I U L C U' C' ∧
        ∀ ξ : HeckeTransfer X.U X.D Z.U Z.D,
        let q := ξ.transfer.val
        B.Specializes P q C C' ∧
        ∀ {c : K ≃+* K} (j : Late.CuspidalEmbedding c A)
          (s : Blocks c) (hd : degree s.sum = N),
          let ψ := j.parameter s hd
          Elliptic A ψ.val.val ∧
          ((∀ S (h : X.V ⊆ S),
            let J := D.level S h
            H.AtRadius J (P.t ψ) (I (P.t ψ)) ∧ H.Sources P R J q (P.t ψ) (P.c ψ)) →
            Late.Evaluation P D B q C C' ψ)

end Langlands.Endoscopy.Classification

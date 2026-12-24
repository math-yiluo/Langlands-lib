import Langlands.Stabilization.Spectral.AdelicTransferTrace
import Langlands.Endoscopy.TransferFactor.RootProductStatement

/-! # Change of local normalization on the rows of adelic transfer -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Langlands.FiniteTensor

namespace Langlands.Stabilization.Global
open Spectral Spectral.AdelicTwist.Stability

universe v w

namespace HeckeNormalization

variable {F : Type} [Field F] [NumberField F] (e : Place F → ℂˣ)

/-- Multiply all the infinite scalars on the joint infinite block. -/
def scalar : Block F → ℂˣ
  | none => ∏ v : InfinitePlace F, e (.inl v)
  | some p => e (.inr p)

def Contains (V : Finset (FinitePlace F)) : Prop :=
  ∀ p ∉ V, e (.inr p) = 1

variable {A B : OrbitalFamily.{0,0,0} (Block F)} (R : MatchingFamily A B)

/-- The same matching locus and the same orbital functionals, with the
specified change made on every coefficient of the local matching sum. -/
def rows : MatchingFamily A B where
  atPlace i :=
    { regular := (R.atPlace i).regular
      coeff := fun j => (scalar e i : ℂ) • (R.atPlace i).coeff j }

def SameAt (V : Finset (FinitePlace F)) : Prop :=
  ∀ x y, (rows e R).MatchesAt (blocks (places V)) x y ↔
    R.MatchesAt (blocks (places V)) x y

variable {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [IsAffine J.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
  {D : AdelicTwist F G} {D' : AdelicTwist F J}
  {K : AdelicLevels F G} {K' : AdelicLevels F J}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
  {H : D'.Stability} (M : TransferTests D K S H)

structure Valid : Prop where
  inputs : (rows e M.rows).Inputs (blocks (places M.bad))
  matchesAt : ∀ V, M.bad ⊆ V → SameAt e M.rows V

/-- Keep the adelic tests and all comparison maps. -/
def change (h : Valid e M) : TransferTests D K S H :=
  { M with
    rows := rows e M.rows
    inputs := h.inputs
    lift := fun V hV f hf x hx y hy =>
      M.lift V hV f hf x hx y ((h.matchesAt V hV x y).mp hy) }

end HeckeNormalization

open HeckeNormalization

/-- Product-one rescaling preserves the matching equations and the
transferred trace, including the stage of the match. -/
def HeckeNormalizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (e : Place F → ℂˣ), HasFiniteProduct e 1 →
    (∃ V, HeckeNormalization.Contains e V) ∧
    (∀ (V : Finset (FinitePlace F)), HeckeNormalization.Contains e V →
      (∏ i ∈ blocks (places V), scalar e i) = 1 ∧
      ∀ {A B : OrbitalFamily.{0,0,0} (Block F)} (R : MatchingFamily A B),
        SameAt e R V ∧
        ((rows e R).Inputs (blocks (places V)) ↔ R.Inputs (blocks (places V))) ∧
        ∀ (f : A.Test (blocks (places V))) (g : B.Test (blocks (places V))),
          (rows e R).Matches f g ↔ R.Matches f g) ∧
    ∀ {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
      [IsAffine J.X.left] [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType J.X.hom]
      {D : AdelicTwist F G} {D' : AdelicTwist F J}
      {K : AdelicLevels F G} {K' : AdelicLevels F J}
      {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D' K' ram I}
      {H : D'.Stability} (M : TransferTests D K S H),
      HeckeNormalization.Contains e M.bad →
      ∃ h : Valid e M, (∀ V f g, (change e M h).IsMatch V f g ↔ M.IsMatch V f g) ∧
        ∀ a f, (change e M h).transfer a f = M.transfer a f

end Langlands.Stabilization.Global

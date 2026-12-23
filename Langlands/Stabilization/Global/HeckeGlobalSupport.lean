import Langlands.Stabilization.Global.HeckeFamilyCount
import Langlands.Stabilization.Global.HeckeExhaustion
import Langlands.Stabilization.Global.HeckeProductBlocks

/-! # Global support and exhaustion from the product character comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Global

universe u i w v k j p d m y

namespace HeckeSystem.SimpleFamily
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
  [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
  {E : Type i} {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- For each excluded label choose just one set of irreducible
realizations admitting the local character expansions and transfer. -/
def LocalModels : Prop :=
  ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → ∃ M : J.Models t c,
    FamilySystem.PositiveExpansion.Localizes.{w,i,0,i,0,j,p,d,m,y} (J.expansion t c M)

/-- The trace identity before using positivity and the resulting
vanishing on the entire selected subspace. -/
structure Exclusion (t : ℝ) (c : Z.U.CA Z.D) : Prop where
  comparison : J.OffImage t c
  empty : ∀ e : J.simple, J.fibre t c e = ∅
  trace : ∀ e : J.simple, ∀ f,
    operatorTrace ((J.stage e).D.operator (B.M e.val).T.transfer.val t c f) = 0

end HeckeSystem.SimpleFamily

/-- The preliminary comparison for the weighted compression traces of a
simple family, with explicit lower-degree induction. -/
def HeckeGlobalSupportStatement : Prop :=
  PreliminaryLemmas.{u,i,w,v,k} → HeckePreliminaryStatement.{u,i,w,v,k} →
  ProductLemmas.{w,i,0,i,0,j,p,d,m,y} → HeckeProductBlocksStatement.{w,i,0,i,0,j,p,d,m,y} →
  HeckeComparisonStatement.{i,0} → HeckeExhaustionStatement.{u,i} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K]
    [Algebra F K] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom] {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a) (H : J.Resolutions),
    (∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → H.SpectralBounds t c) →
    HeckeSystem.SimpleFamily.LocalModels.{u,i,w,j,p,d,m,y} J →
    J.CharacterInputs ∧
    ∀ (R : HeckeRanks F K A) (D : J.Preliminary.{u,i,w,v,k} R), R.Below N →
      (∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → J.Exclusion t c) ∧
      ∀ e : J.simple, let G := J.stage e
        G.Supported ∧ G.Exhaustive ∧ G.Decomposition ∧
        ∀ t (ht : 0 ≤ t), let O := D.proper t ht e
          G.ParameterExpansion t O.I G.invariant ∧ G.ParameterExpansion t O.L G.stable

end Langlands.Stabilization.Global

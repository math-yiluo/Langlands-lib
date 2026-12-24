import Langlands.Stabilization.Global.BlockLifting
import Langlands.Stabilization.Global.SimpleInfinity
import Langlands.Stabilization.Global.SimpleFinite
import Langlands.Stabilization.Global.HeckeWeights
import Langlands.Global.FiniteCompletionLocalField

/-! # Prescribing one member of the global comparison family -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Stabilization.Global

universe u i w b z m j

namespace FamilySystem.BlockRealization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G} {A : FamilySystem.{w,i,0} D L a} {e : A.E}
  {τ : HeckeData.Symmetries F G} (B : A.BlockRealization e τ)

/-- The local geometry and coordinate comparison at the completion at `p`. -/
def FiniteModel (p : FinitePlace F) : Prop :=
  letI : ValuativeRel (FiniteCompletion F p) := FiniteCompletion.valuativeRel p
  letI : IsNonarchimedeanLocalField (FiniteCompletion F p) :=
    FiniteCompletion.isNonarchimedeanLocalField p
  letI : CharZero (FiniteCompletion F p) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F p)).injective
  ∃ (Z : Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.{0,b} (FiniteCompletion F p))
    (R : RowLaws.{0}) (_ : Z.GeometricTransfer.{0,b,z} R) (d : Z.Ell),
    Z.SimpleGeometry d ∧ (B.place p).FromLocal Z d

/-- Spectral coordinates for the whole archimedean product at once. -/
def InfiniteModel : Prop :=
  ∃ (I J : Type) (P : Langlands.Endoscopy.Archimedean.PW.Data I) (idx : J → I)
    (C : SimpleSpectrum.Charts P idx) (S : Type) (_ : AddCommGroup S) (_ : Module ℂ S),
    Nonempty (SimpleSpectrum.Model C B.joint S)

end FamilySystem.BlockRealization

/-- Local transfer results and the global assembly and family lemmas. -/
structure SimpleGlobalLemmas : Prop where
  finite : SimpleFiniteStatement.{0,b,z,0,0,0}
  levi : SimpleLeviStatement.{0,b}
  coordinate : SimpleCoordinateStatement.{0,0,b,0,0,0}
  descent : LeviSemisimpleDescentStatement.{0}
  comparison : LocalRowComparisonStatement.{0,b}
  infinite : SimpleInfinityStatement.{0,0,0,0,0,0}
  blocks : BlockLiftingStatement.{w,i,0}
  tests : PlaceTestsStatement
  slices : FiniteSlicesStatement
  product : StandardModel.FinitePlaceProductStatement
  levels : HeckeLevelsStatement
  restricted : RestrictedHeckeStatement
  assembly : HeckeAssemblyStatement
  projection : FamilyProjectionStatement.{w,i,0,0,0,m,j}
  family : HeckeFamilyStatement.{w,i,0,0,0,m,j}

/-- Projection and the embedding predicate for the simple members of a
Hecke comparison, with a common source for every prescribed representative. -/
def SimpleGlobalStatement : Prop :=
  SimpleGlobalLemmas.{i,w,b,z,m,j} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a),
    B.Admissible → B.SymmetricTransfer J.σ →
    ∀ (e : J.simple) {τ : HeckeData.Symmetries F Z.G}
      (D : J.system.BlockRealization e.val τ),
      (∃ f : Z.D.symmetric τ, f.val 1 ≠ 0) → D.InfiniteModel →
      (∀ p, D.FiniteModel.{i,w,b,z} p) →
      J.system.Lifts e.val ∧ Function.Surjective (J.system.member e.val) ∧
      (∀ g : J.system.Test e.val, ∃ (f : Z.D.space) (Y : J.system.Fam),
        J.system.Matches f Y.val ∧ J.system.member e.val Y = g) ∧
      ∀ {C : ComponentTerms.{0,0}} (T : SpectralSide.{0,0,m,j} C)
        (b : T.Fam ≃ J.system.Fam) (c : C.H ≃ J.system.Test e.val),
        (∀ Y, c (T.member Y) = J.system.member e.val (b Y)) → T.Embeds

end Langlands.Stabilization.Global

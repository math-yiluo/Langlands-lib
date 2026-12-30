import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransfer
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalBalance
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureDescent

/-! # The proper lifting criterion on a common family of local tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6500
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
open Langlands.Endoscopy.Parameter.GlobalGL Packet
open Langlands.Stabilization
open Langlands.Endoscopy.Tempered
universe u v x c g m f h s a w y k r d b e
universe v' p' r' g' d' w' u₁ u₂ u₃ o

namespace ProperDescent

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F}

/-- The two regroupings at each level test, with their common outer subgroup. -/
def Regrouping
    (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
    {S : Finset (FinitePlace F)} (h : X.V ⊆ S)
    (A₀ : ComponentForms ψ X.D σ p) (T : Fibres A₀)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0}) (hσ : SigmaStatement)
    {O : Type o} [Group O] (H₀ : Subgroup O) (e₀ : J) : Prop :=
  e₀ ∈ B.active S ∧ B.iota e₀ = 1 ∧
    let δ := D.level S h
    let I := (A₀.terms hs ha).S
    let sign := fun x : I => (((A₀.terms hs ha).sign x : ℤ) : ℂ)
    ∀ (l : X.Level S) (hl : l.val ∈ X.D.symmetric σ),
      let f : X.D.symmetric σ := ⟨l.val, hl⟩
      Nonempty (LevelComparison.RegularAt.{u₁,u₂,0,0} H δ (δ.fibre (q ∘ classOf) t c) l
        (I := I) T.weyl H₀.index 1 sign (fun x j => T.op x j f)) ∧
      ∃ y : B.Tests, B.Matching S l y ∧
        let value := fun e => (B.Y e).component (q ∘ (B.M e).T.transfer.val) (Y e) c (y e)
        Nonempty (LevelComparison.EllipticAt.{u₁,u₂,u₃,0} (B.active S) B.iota value
          (I := I) A₀.barred.group T.reps hσ.constants H₀.index 1
          (A₀.barred.proj ψ.distinguished).val ψ.s sign (fun x s => T.endo x s f))

/-- Both products are tested on the same complementary family. The
proportionality at the distinguished place is required on a spanning set. -/
def Factors {σ : HeckeData.Symmetries F X.G} (A : ComponentForms ψ X.D σ p) (T : Fibres A)
    {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    {D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E}
    (U : PurePlaces D X.G p) (ht : U.Admissible X.D σ)
    {index : J → ψ.Components} (R : U.LocalForms ψ index) : Prop :=
  R.Products ht A ∧
  (Submodule.span ℂ (Set.range (fun l =>
    (⟨_, ht.here_mem l⟩ : X.D.localTests σ (.inr p)))) = ⊤) ∧
  (∀ x : ψ.Components, ∃ (α : ℂ) (β : (D.S ⊕ D.A) ⊕ D.W → ℂ),
    α * (∏ j ∈ (Finset.univ.disjSum Finset.univ : Finset (D.S ⊕ D.A)), β (.inl j)) = 1 ∧
    (∀ j, β (.inr j) = 1) ∧
    (∀ l, let f := D.distinguished.space.eval l ∘ U.here
          (R.main x).op f = α * (R.main (ψ.s * x)).endo f) ∧
    ∀ z : D.Test, ∀ j ∈ PurePlaces.window z,
      (R.rest x j).op (U.factor z.src j) = β j * (R.rest (ψ.s * x) j).endo (U.factor z.src j)) ∧
  ∃ _ : TopologicalSpace ↥(X.D.awayTests σ (.inr p)),
    let pure : D.Test → X.D.awayTests σ (.inr p) := fun z => ⟨_, ht.rest_mem z⟩
    Dense (Submodule.span ℂ (Set.range pure) : Set ↥(X.D.awayTests σ (.inr p))) ∧
    (∀ x, Continuous (A.opAway x)) ∧ (∀ x, Continuous (A.endoAway x)) ∧
    (∀ x, PureDescent.Operator (Z := X) A pure T x) ∧
    (∀ x, (T.reps x).Nonempty → Nonempty (PureDescent.Endoscopic (Z := X) A pure T x))

end ProperDescent

/-- Supply the proper alternative of the transfer comparison by checking
local identities on the source tests of one simultaneous family. -/
def ProperDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v',p',r',g',d',w'} X)
    (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
    {S : Finset (FinitePlace F)} (h : X.V ⊆ S)
    {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {p : FinitePlace F}
    (A₀ : ComponentForms ψ X.D σ p) (T : Fibres A₀)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0}) (hσ : SigmaStatement)
    {O : Type o} [Group O] (H₀ : Subgroup O) (e₀ : J)
    {J₀ : Type x} {N : Simultaneous.Lifts.{x,c} J₀} {E : Type f}
    {D₀ : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E}
    (U : PurePlaces D₀ X.G p) (ht : U.Admissible X.D σ)
    {index : J₀ → ψ.Components} (R : U.LocalForms ψ index),
    IsEmpty M.C → ProperDescent.Factors (X := X) A₀ T U ht R →
    ProperDescent.Regrouping.{u,v,u₁,u₂,u₃,o} D q t c H B Y σ h A₀ T hs ha hσ H₀ e₀ →
    M.LiftedAt.{v',p',r',g',d',w',u,v,u₁,u₂,u₃,o} D q t c H B Y σ h

end Langlands.Endoscopy.GlobalPacket.Exhaustion

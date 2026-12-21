import Langlands.Endoscopy.GenericIntertwining.PadicLeftCocycle
import Langlands.Endoscopy.GenericIntertwining.LeviDeterminantProof
import Langlands.Endoscopy.GenericIntertwining.LambdaPowersProof
import Langlands.Endoscopy.GenericIntertwining.WeilDeligneProductProof
import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactorsProof

/-! # The p-adic scalar calculation on normalized induced sections -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.NonabelianSystem VirtualRepresentation
open LiftScalar Aubert.General

universe u v i r t x g d

namespace PadicLift

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  {ψ : AdditiveCharacter F E} (e : ReciprocityFamily F) (ε : Assignment.{u,v} F)
  (hε : IsSystem F e ε) (μ : SelfDualMeasure F E ψ) (w : weilSubgroup F E)
  {I : Type i} {R : Type r} {T : Type t} {X : Type x}
  [AddCommGroup I] [DecidableEq I] [AddCommGroup R] [DecidableEq R]
  [AddCommGroup T] [AddCommGroup X]

theorem RootData.pinned_eq (a : RootData F E ψ) :
    (a.toRank e ε hε μ).pinned = a.pinned := by
  cases a <;> rfl

/-- Extension constants and induced characters satisfy all rank-one power laws. -/
theorem RootData.laws (hw : reciprocityUnits F e E w = -1) (a : RootData F E ψ) :
    (a.toRank e ε hε μ).Laws (weilDetAt F E w) := by
  have h (A : FieldData F E ψ) := lambdaPowers F e ε hε E A.L A.le ψ μ A.measure w hw
  cases a with
  | sl A => exact (h A).1
  | su A B _ η _ _ _ =>
    exact ⟨(h A).1, (h A).2, (h B).2, determinant_sq_of_neg_one F e ε hε E ψ μ.val w hw
      (induce F E A.L A.le (ExactGrothendieckGroup.characterClass η))⟩

/-- Splitting the determinant of a parameter into its torus and pinned parts. -/
theorem LeviPart.split {A : Pair.{u,v} F E} (hA : A.toFiniteRepresentation.IsContinuous)
    {P : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F E)} (hP : P.IsContinuous)
    {torus : T →+ Additive ℂˣ} {s : Finset T} (h : LeviPart w A P torus s) :
    weilDetAt F E w (underlyingClass F E A hA) = torus (∑ α ∈ s, α) +
      weilDetAt F E w (ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E) ⟨P, hP⟩) := by
  apply Additive.toMul.injective
  apply Units.ext
  rw [toMul_add, Units.val_mul]
  change (ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
      (underlyingClass F E A hA) w : ℂ) = ((torus (∑ α ∈ s, α)).toMul : ℂ) *
    (ExactGrothendieckGroup.determinantCharacter (ContinuousPredicate F E)
      (ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E) ⟨P, hP⟩) w : ℂ)
  rw [underlyingClass, ExactGrothendieckGroup.determinantCharacter_ofRepresentation_apply,
    ExactGrothendieckGroup.determinantCharacter_ofRepresentation_apply]
  exact leviDeterminant (A.representation w) (P.representation w) torus s h

variable {w} {A : Family.{u,v} F E ψ I R} (C : Action T X A w)

def Action.comparison : Comparison I T X (Virtual.{u,v} F E) where
  embed := C.embed
  inj := C.inj
  x := C.x
  coroots := C.coroots
  restrict := C.restrict
  weight := C.weight
  character := C.torus.comp C.embed
  det := weilDetAt F E w
  parameter β := underlyingClass F E (A.pair β) (A.cont β)
  pinned β := ExactGrothendieckGroup.ofRepresentation (ContinuousPredicate F E)
    ⟨C.pinned β, C.cont β⟩

/-- Assemble the two root partitions, Tate's formula and the extension laws. -/
theorem Action.compatible (hw : reciprocityUnits F e E w = -1) (Φ : GeometricFrobenius F E) :
    Compatible (A.factors e ε hε μ Φ) C.comparison where
  lift := C.lift
  maps := C.maps
  weights := C.weights
  tate β hβ := by
    obtain ⟨iso⟩ := A.opposite β hβ
    have ht := weilDeligneProduct F e ε hε E ψ μ w hw (A.pair β) (A.pair (-β))
      (A.cont β) (A.cont (-β)) iso Φ (1/2)
    rw [show (1 : ℂ) - 1/2 = 1/2 by ring] at ht
    exact ht
  split β hβ := by
    have hs := (C.levi β hβ).split w (A.cont β) (C.cont β)
    rw [← C.weights β hβ] at hs
    exact hs
  decompose := by
    change (∑ β ∈ A.dual.returning, C.comparison.pinned β) =
      ∑ a ∈ A.reduced.returning, ((A.root a).toRank e ε hε μ).pinned
    calc
      _ = ∑ β ∈ A.dual.returning, ∑ a ∈ A.reduced.returning, C.piece β a :=
        Finset.sum_congr rfl C.rows
      _ = ∑ a ∈ A.reduced.returning, ∑ β ∈ A.dual.returning, C.piece β a := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a ha =>
        (C.cols a ha).symm.trans ((A.root a).pinned_eq e ε hε μ).symm
  even a ha := by
    change ((A.root (-a)).toRank e ε hε μ).factor = ((A.root a).toRank e ε hε μ).factor
    rw [A.even a ha]
  rank_laws a _ := (A.root a).laws e ε hε μ w hw

end PadicLift

theorem padicLeftCocycle_of_factors
    (hL : LeftCocycleFromFactorsStatement.{g,d,i,r,t,x,max (u+1) (v+1)}) :
    PadicLeftCocycleStatement.{u,v,i,r,t,x,g,d} := by
  intro p _ F e ε hε E ψ μ w hw Φ I R T X _ _ _ _ _ _ A C G _ _ _ _ D D' D''
    a b c q Q Q' Q'' h₁ h₂ h V _ _ π evalNegOne hz hs hπ
  exact hL q h₁ h₂ h π (A.factors e ε hε μ Φ) C.comparison evalNegOne
    (C.compatible e ε hε μ hw Φ) hz hs hπ

theorem padicLeftCocycle : PadicLeftCocycleStatement :=
  padicLeftCocycle_of_factors leftCocycleFromFactors

end Langlands.Endoscopy.GenericIntertwining

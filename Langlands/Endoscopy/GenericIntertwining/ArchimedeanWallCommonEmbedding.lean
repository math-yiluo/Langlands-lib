import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallMoments
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRatio

/-! # One inducing embedding for both parabolics of a common Levi -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean WeylLift Function

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {A : ParabolicPair P.zeroLevi} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} A.zeroLeviSubgroup} {x : A.ComplexDual}

namespace RefinementComparison

/-- Transport of the source embedding together with the refined lift. -/
structure Target (w : WeylLift P Q) (a : InducingMap σ τ x) where
  B : ParabolicPair Q.zeroLevi
  W : WeylLift (P.refinement A) (Q.refinement B)
  rep : W.rep = w.rep
  inner : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)
  υ : HilbertRepresentation.{v,d} B.zeroLeviSubgroup
  y : B.ComplexDual
  comparison : RefinementComparison w W σ τ υ x y
  source_eq : comparison.a = a

private theorem equal_split (hw : w.rep = 1) : P.splitPart = Q.splitPart := by
  apply le_antisymm
  · intro X hX
    have e := w.split_symm_eq_ad ⟨X,hX⟩
    rw [hw, R.ad_one] at e
    exact (show (w.split.symm ⟨X,hX⟩ : 𝔸) = X from e) ▸ (w.split.symm ⟨X,hX⟩).property
  · intro X hX
    have e := w.split_eq_ad ⟨X,hX⟩
    rw [hw, inv_one, R.ad_one] at e
    exact (show (w.split ⟨X,hX⟩ : 𝔸) = X from e) ▸ (w.split ⟨X,hX⟩).property

private def change (h : P.splitPart = Q.splitPart) : ParabolicPair R :=
  { P with
    regular := Q.regular
    regular_mem := by rw [h]; exact Q.regular_mem
    regular_spec := by rw [h]; exact Q.regular_spec }

private theorem change_eq (h : P.splitPart = Q.splitPart) : change h = Q := by
  cases P
  cases Q
  cases h
  rfl

private def changedLift (h : P.splitPart = Q.splitPart) : WeylLift P (change h) where
  rep := 1
  levi := ContinuousMulEquiv.refl _
  split := LinearEquiv.refl _ _
  conjM _ := by rw [inv_one, one_mul, mul_one]; rfl
  conjA _ := by rw [inv_one, one_mul, mul_one]; rfl

private def refinedLift (h : P.splitPart = Q.splitPart) (A : ParabolicPair P.zeroLevi) :
    WeylLift (P.refinement A) ((change h).refinement A) where
  rep := 1
  levi := ContinuousMulEquiv.refl _
  split := LinearEquiv.refl _ _
  conjM _ := by rw [inv_one, one_mul, mul_one]; rfl
  conjA _ := by rw [inv_one, one_mul, mul_one]; rfl

set_option maxHeartbeats 1400000 in
private def changedTarget (h : P.splitPart = Q.splitPart) (a : InducingMap σ τ x)
    (ha : Continuous a.atOne) (hi : Injective a.j) : Target (changedLift h) a where
  B := A
  W := refinedLift h A
  rep := rfl
  inner := by change R.ad (1 : G)⁻¹ (A.regularElement : 𝔸) = _; rw [inv_one, R.ad_one]
  υ := τ
  y := x
  comparison := {
    a := a
    b := ⟨a.j, a.eval⟩
    ha := ha
    hb := ha
    ia := hi
    ib := hi
    E := ContinuousLinearEquiv.refl ℂ τ.Space
    action := fun _ _ => rfl
    parameter := fun _ => rfl
    eval := fun v => ⟨v, rfl, rfl⟩ }
  source_eq := rfl

private def transport {Q' : ParabolicPair R} {w' : WeylLift P Q'} {a : InducingMap σ τ x}
    (hQ : Q' = Q) (he : w'.rep = w.rep) (C : Target w' a) : Target w a := by
  subst Q'
  have hh := eq_of_rep he
  subst w'
  exact C

/-- The identity representative permits the same inducing map at the target. -/
def commonTarget (hw : w.rep = 1) (a : InducingMap σ τ x) (ha : Continuous a.atOne)
    (hi : Injective a.j) : Target w a :=
  transport (change_eq (equal_split hw)) hw.symm (changedTarget (equal_split hw) a ha hi)

end RefinementComparison
end Langlands.Endoscopy.GenericIntertwining.SmoothModel

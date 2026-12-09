import Langlands.Representation.Shahidi.JacquetStagesFactorEvaluation
import Langlands.Representation.Shahidi.JacquetOrderedFactorMaps
import Langlands.Representation.Shahidi.NestedLeviJacquetIntegrands
import Langlands.Representation.Shahidi.OrderedJacquetStages
import Langlands.Representation.Shahidi.ThreeBlockJacquetCoordinates
import Langlands.Representation.Induction.RankCast

/-!
# Ordered regrouping for the two nested Jacquet models

Each bracketing is mapped to the same three ordered inducing factors. The
merged pair is identified factor by factor and the unmerged factor uses
evaluation in one-block induction. Rank transport keeps the matrix entries.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shahidi

open GeneralLinear Whittaker HarmonicAnalysis Parabolic
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData) {a b c : ℕ}

local notation "A[" x "]" => Nat.succ x

variable (σ₁ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[a]) F.Carrier))
  (σ₂ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[b]) F.Carrier))
  (σ₃ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (A[c]) F.Carrier))

local notation "π₁" => σ₁.representation
local notation "π₂" => σ₂.representation
local notation "π₃" => σ₃.representation
local notation "π₁₂" => PadicField.TopologicalData.normalizedProductInduced
  T (twoBlocks (A[a]) (A[b]) (Nat.succ_pos a) (Nat.succ_pos b)) (pairFamily π₁ π₂)
local notation "π₂₃" => PadicField.TopologicalData.normalizedProductInduced
  T (twoBlocks (A[b]) (A[c]) (Nat.succ_pos b) (Nat.succ_pos c)) (pairFamily π₂ π₃)
local notation "B_L" => threeBlocksRight (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "B_R" => threeBlocks (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "D_L" => twoBlockShape (a + 1 + b) c
local notation "D_R" => twoBlockShape a (b + 1 + c)
local notation "πL" => PadicField.TopologicalData.normalizedProductInduced T D_L (pairFamily π₁₂ π₃)
local notation "πR" => PadicField.TopologicalData.normalizedProductInduced T D_R (pairFamily π₁ π₂₃)
local notation "S_L" => rightRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "S_R" => leftRefinement (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e_L" => rightLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "e_R" => leftLabelEquiv (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_L" => rightLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "h_R" => leftLabelEquiv_size (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "hc_L" => rightLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "hc_R" => leftLabelEquiv_index (A[a]) (A[b]) (A[c])
  (Nat.succ_pos a) (Nat.succ_pos b) (Nat.succ_pos c)
local notation "σ₀" => threeBlockSmoothFamily σ₁ σ₂ σ₃

private theorem leftPairShape :
    S_L 0 = twoBlocks (A[a]) (A[b]) (Nat.succ_pos a) (Nat.succ_pos b) := rfl

private theorem rightPairShape :
    S_R 1 = twoBlocks (A[b]) (A[c]) (Nat.succ_pos b) (Nat.succ_pos c) := rfl

private theorem leftSingletonShape : S_L 1 = oneBlock (A[c]) (Nat.succ_pos c) := rfl

private theorem rightSingletonShape : S_R 0 = oneBlock (A[a]) (Nat.succ_pos a) := rfl

private abbrev representationCarrier {G : Type uF} [Monoid G] {V : Type uV}
    [AddCommGroup V] [Module ℂ V] (_ : Representation ℂ G V) := V

private def leftFactorEquivType (i : Fin 2) :
    letI := T.topology
    Type (max uF uV) :=
  letI := T.topology
  Representation.Equiv
    (((T.normalizedProductInductionFunctor.{uF, max uF uV} (S_L i)).obj
      (orderedRefinementInnerFamily F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ i)).representation)
    (pairFamily π₁₂ π₃ i)

private def rightFactorEquivType (i : Fin 2) :
    letI := T.topology
    Type (max uF uV) :=
  letI := T.topology
  Representation.Equiv
    (((T.normalizedProductInductionFunctor.{uF, max uF uV} (S_R i)).obj
      (orderedRefinementInnerFamily F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ i)).representation)
    (pairFamily π₁ π₂₃ i)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private def leftPairEquiv :
    leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 0 := by
  let := T.topology
  change Representation.Equiv _ π₁₂
  let E := orderedInnerEquiv.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ 0
    (C := twoBlocks (A[a]) (A[b]) (Nat.succ_pos a) (Nat.succ_pos b))
    leftPairShape (pairSmoothFamily T σ₁ σ₂) (by funext j; fin_cases j <;> rfl)
    (W := representationCarrier π₁₂)
    (pairSmoothFamilyProductEquiv.{uF, max uF uV} T (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂)
  exact E

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
private def leftSingletonEquiv :
    leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 1 := by
  let := T.topology
  change Representation.Equiv _ π₃
  let E := orderedInnerEquiv.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ 1
    (C := oneBlock (A[c]) (Nat.succ_pos c)) leftSingletonShape (fun _ => σ₃)
    (by funext j; fin_cases j; rfl) (W := (σ₃ : Type (max uF uV)))
    (oneBlockInductionEquiv T (Nat.succ_pos c) π₃ σ₃.isSmooth)
  exact E

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private def rightSingletonEquiv :
    rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 0 := by
  let := T.topology
  change Representation.Equiv _ π₁
  let E := orderedInnerEquiv.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ 0
    (C := oneBlock (A[a]) (Nat.succ_pos a)) rightSingletonShape (fun _ => σ₁)
    (by funext j; fin_cases j; rfl) (W := (σ₁ : Type (max uF uV)))
    (oneBlockInductionEquiv T (Nat.succ_pos a) π₁ σ₁.isSmooth)
  exact E

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
private def rightPairEquiv :
    rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ 1 := by
  let := T.topology
  change Representation.Equiv _ π₂₃
  let E := orderedInnerEquiv.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ 1
    (C := twoBlocks (A[b]) (A[c]) (Nat.succ_pos b) (Nat.succ_pos c))
    rightPairShape (pairSmoothFamily T σ₂ σ₃) (by funext j; fin_cases j <;> rfl)
    (W := representationCarrier π₂₃)
    (pairSmoothFamilyProductEquiv.{uF, max uF uV} T (Nat.succ_pos b) (Nat.succ_pos c) σ₂ σ₃)
  exact E

section FactorCases

attribute [local irreducible] leftFactorEquivType rightFactorEquivType

private def leftFactorEquiv :
    letI := T.topology
    ∀ i : Fin 2, leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ i :=
  letI := T.topology
  Fin.cases (motive := leftFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃)
    (leftPairEquiv.{uF, uV} F T σ₁ σ₂ σ₃) (Fin.cases (leftSingletonEquiv.{uF, uV} F T σ₁ σ₂ σ₃) finZeroElim)

private def rightFactorEquiv :
    letI := T.topology
    ∀ i : Fin 2, rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃ i :=
  letI := T.topology
  Fin.cases (motive := rightFactorEquivType.{uF, uV} F T σ₁ σ₂ σ₃)
    (rightSingletonEquiv.{uF, uV} F T σ₁ σ₂ σ₃) (Fin.cases (rightPairEquiv.{uF, uV} F T σ₁ σ₂ σ₃) finZeroElim)

end FactorCases

set_option maxHeartbeats 800000 in
/-- Flatten the bracketing with the first two blocks merged. -/
def leftNestedToFlat :
    letI := T.topology
    Representation.Equiv πL ((T).normalizedProductInduced B_L (fun i => (σ₀ i).representation)) :=
  letI := T.topology
  orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ hc_L
    (pairFamily π₁₂ π₃) (leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)

set_option maxHeartbeats 800000 in
/-- Flatten the bracketing with the last two blocks merged. -/
def rightNestedToFlat :
    letI := T.topology
    Representation.Equiv πR ((T).normalizedProductInduced B_R (fun i => (σ₀ i).representation)) :=
  letI := T.topology
  orderedNestedToFlatWithFactors.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ hc_R
    (pairFamily π₁ π₂₃) (rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)

set_option maxHeartbeats 800000 in
/-- Regroup the left-associated section into the right-associated section,
keeping the three-factor normalized section fixed under rank transport. -/
def threeBlockJacquetRegrouping :
    letI := T.topology
    Representation.Equiv πL ((πR).comp ((GeneralLinear.reindex (R := F.Carrier)
      (finCongr (Nat.add_assoc (A[a]) (A[b]) (A[c])))).toMonoidHom)) :=
  letI := T.topology
  let h := Nat.add_assoc (A[a]) (A[b]) (A[c])
  let E := (T).normalizedProductInducedRankCastEquiv B_L h (fun i => (σ₀ i).representation)
  let R := rightNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃
  equivTrans (leftNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃)
    (equivTrans E.symm (equivPrecomp R.symm (GeneralLinear.reindex (R := F.Carrier)
      (finCongr h)).toMonoidHom))

open FiniteTensor

private abbrev stageInducingRep {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) :=
  let D := twoBlockShape m n
  twist (T.parabolicHalfModulus D) ((D.blockTensor (pairFamily ρ τ)).comp (D.leviProjection F.Carrier))

private abbrev stageSections {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W) :=
  letI := T.topology
  Induction.SmoothFunctions (twoBlockParabolic F m n) (stageInducingRep F T ρ τ)

private abbrev stageEval {m n : ℕ} {V W : Type uV}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup (m + 1 + (n + 1))
  Induction.FiniteProductTensorBijective.evalLinear (twoBlockParabolic F m n) (stageInducingRep F T ρ τ) g

private def bundledPairForms {m n : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear (A[m]) F.Carrier))
    (τ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear (A[n]) F.Carrier))
    (ℓ : letI := T.topology; (σ : Type uV) →ₗ[ℂ] ℂ)
    (k : letI := T.topology; (τ : Type uV) →ₗ[ℂ] ℂ) :
    letI := T.topology
    ∀ j, (pairSmoothFamily T σ τ j : Type uV) →ₗ[ℂ] ℂ
  | 0 => ℓ
  | 1 => k

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem bundledPair_eval {m n : ℕ}
    (σ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear (A[m]) F.Carrier))
    (τ : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear (A[n]) F.Carrier))
    (ℓ : letI := T.topology; (σ : Type uV) →ₗ[ℂ] ℂ)
    (k : letI := T.topology; (τ : Type uV) →ₗ[ℂ] ℂ)
    (g : GeneralLinear (A[m] + A[n]) F.Carrier)
    (v : letI := T.topology; stageSections F T σ.representation τ.representation) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup (A[m] + A[n])
    let C := twoBlockShape m n
    let ρ := fun j => (pairSmoothFamily T σ τ j).representation
    productFunctional (bundledPairForms F T σ τ ℓ k)
      (Induction.eval (C.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus C) ((C.blockTensor ρ).comp (C.leviProjection F.Carrier)))
        ((pairSmoothFamilyProductEquiv T (Nat.succ_pos m) (Nat.succ_pos n) σ τ).symm v) g) =
      pairFunctional ℓ k (stageEval F T σ.representation τ.representation g v) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (A[m] + A[n])
  let C := twoBlockShape m n
  let ρ := fun j => (pairSmoothFamily T σ τ j).representation
  let ρ' := pairFamily σ.representation τ.representation
  let E : ∀ j, Representation.Equiv (ρ j) (ρ' j) := fun j => match j with
    | 0 => Representation.Equiv.refl _
    | 1 => Representation.Equiv.refl _
  let Q := pairSmoothFamilyProductEquiv T (Nat.succ_pos m) (Nat.succ_pos n) σ τ
  let L := bundledPairForms F T σ τ ℓ k
  have hQ : Q = T.normalizedProductInducedEquiv C (σ := ρ) (τ := ρ') E := by
    unfold Q pairSmoothFamilyProductEquiv
    apply congrArg (T.normalizedProductInducedEquiv C (σ := ρ) (τ := ρ'))
    funext j
    fin_cases j <;> rfl
  have hInv : Q.symm v =
      T.normalizedProductInducedEquiv C (σ := ρ') (τ := ρ) (fun j => (E j).symm) v :=
    (congrArg (fun e => e.symm v) hQ).trans (by rfl)
  let ev := fun f => productFunctional L
    (Induction.eval (C.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus C) ((C.blockTensor ρ).comp (C.leviProjection F.Carrier))) f g)
  have he := normalizedProductInducedEquiv_functional_eval T C
    (σ := ρ') (τ := ρ) (fun j => (E j).symm) L g v
  have hforms : (fun j => (L j).comp (E j).symm.toLinearEquiv.toLinearMap) =
      pairFactorFunctional ℓ k := by
    funext j
    fin_cases j <;> rfl
  let x := stageEval F T σ.representation τ.representation g v
  have hl := congrArg (fun l => productFunctional l x) hforms
  exact (congrArg ev hInv).trans
    (he.trans (hl.trans (LinearMap.congr_fun (productFunctional_pairFactorFunctional ℓ k) x)))

variable (ℓ₁ : letI := T.topology; (σ₁ : Type (max uF uV)) →ₗ[ℂ] ℂ)
  (ℓ₂ : letI := T.topology; (σ₂ : Type (max uF uV)) →ₗ[ℂ] ℂ)
  (ℓ₃ : letI := T.topology; (σ₃ : Type (max uF uV)) →ₗ[ℂ] ℂ)

private def threeFactorForm :
    letI := T.topology
    ∀ i : Fin 3, (σ₀ i : Type (max uF uV)) →ₗ[ℂ] ℂ :=
  letI := T.topology
  fun i => match i with
  | 0 => ℓ₁
  | 1 => ℓ₂
  | 2 => ℓ₃

private abbrev leftInnerForms :=
  letI := T.topology
  orderedRefinementFactorForm F T B_L D_L S_L e_L h_L σ₀
    (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃)

private abbrev leftInnerEval :=
  letI := T.topology
  orderedRefinementInnerEval F T B_L D_L S_L e_L h_L σ₀

set_option maxHeartbeats 1000000 in
private abbrev leftActualFactorEquiv :=
  letI := T.topology
  orderedActualFactorEquiv.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L)
    S_L e_L h_L σ₀ (pairFamily π₁₂ π₃) (leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)

private def leftCellLevi (Z : Matrix (Fin (A[b])) (Fin (A[a])) F.Carrier) :
    (D_L).Levi F.Carrier :=
  (twoBlockLeviEquiv (Nat.succ_pos (a + 1 + b)) (Nat.succ_pos c) F.Carrier).symm
    (twoBlockCellPoint F a b Z, 1)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem leftInnerForms_pullback
    (Z : Matrix (Fin (A[b])) (Fin (A[a])) F.Carrier) :
    letI := T.topology
    orderedActualFactorForms.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L)
        S_L e_L h_L σ₀ (pairFamily π₁₂ π₃) (leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)
        (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃) (leftCellLevi F (c := c) Z) =
      pairFactorFunctional ((pairFunctional ℓ₁ ℓ₂).comp
        (stageEval F T π₁ π₂ (twoBlockCellPoint F a b Z))) ℓ₃ := by
  let := T.topology
  let m := leftCellLevi F (c := c) Z
  let L := leftInnerForms.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃
  unfold orderedActualFactorForms
  funext i
  fin_cases i
  · apply LinearMap.ext
    intro v
    let τ := pairSmoothFamily T σ₁ σ₂
    let Q := pairSmoothFamilyProductEquiv.{uF, max uF uV} T (Nat.succ_pos a) (Nat.succ_pos b) σ₁ σ₂
    let sh := leftPairShape (a := a) (b := b) (c := c)
    let L' := bundledPairForms F T σ₁ σ₂ ℓ₁ ℓ₂
    have hτ : orderedRefinementInnerFamily F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ 0 =
        sh.symm ▸ τ := by funext j; fin_cases j <;> rfl
    have hforms' : orderedInnerShapeForms F T (B := B_L) (D := D_L) S_L e_L h_L σ₀
        0 sh τ hτ L' = L 0 := by funext j; fin_cases j <;> rfl
    have hInner := orderedInnerEquiv_symm_functional_eval.{uF, max uF uV, max uF uV} F T
      (B := B_L) (D := D_L) S_L e_L h_L σ₀ 0 sh τ hτ π₁₂ Q L' (m 0) v
    let y := leftInnerEval.{uF, uV} F T σ₁ σ₂ σ₃ m 0
      (leftActualFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃ 0 v)
    have hchange := congrArg (fun l => productFunctional l y) hforms'.symm
    exact hchange.trans (hInner.trans (bundledPair_eval F T σ₁ σ₂ ℓ₁ ℓ₂ (m 0) v))
  · apply LinearMap.ext
    intro v
    let Q := oneBlockInductionEquiv T (Nat.succ_pos c) π₃ σ₃.isSmooth
    let τ := fun _ : Fin 1 => σ₃
    let L' := fun _ : Fin 1 => ℓ₃
    let sh := leftSingletonShape (a := a) (b := b) (c := c)
    have hτ : orderedRefinementInnerFamily F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ 1 =
        sh.symm ▸ τ := by funext j; fin_cases j; rfl
    have hforms' : orderedInnerShapeForms F T (B := B_L) (D := D_L) S_L e_L h_L σ₀
        1 sh τ hτ L' = L 1 := by funext j; fin_cases j; rfl
    have hInner := orderedInnerEquiv_symm_functional_eval.{uF, max uF uV, max uF uV} F T
      (B := B_L) (D := D_L) S_L e_L h_L σ₀ 1 sh τ hτ π₃ Q L' (m 1) v
    let y := leftInnerEval.{uF, uV} F T σ₁ σ₂ σ₃ m 1
      (leftActualFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃ 1 v)
    have hchange := congrArg (fun l => productFunctional l y) hforms'.symm
    have he := oneBlockInductionEquiv_functional_eval T (Nat.succ_pos c) π₃ σ₃.isSmooth ℓ₃ (Q.symm v)
    have happly := congrArg ℓ₃ (Q.apply_symm_apply v)
    exact hchange.trans (hInner.trans (he.symm.trans happly))

set_option maxHeartbeats 800000 in
private abbrev leftFlatScalar (f : letI := T.topology; stageSections F T π₁₂ π₃)
    (g : GeneralLinear ((A[a] + A[b]) + A[c]) F.Carrier) : ℂ :=
  letI := T.topology
  orderedNestedScalar.{uF, max uF uV, max uF uV} F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ hc_L
    (pairFamily π₁₂ π₃) (leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)
    (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃) f g

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem leftFlatScalar_eval
    (f : letI := T.topology; stageSections F T π₁₂ π₃)
    (g : GeneralLinear ((A[a] + A[b]) + A[c]) F.Carrier)
    (Z : Matrix (Fin (A[b])) (Fin (A[a])) F.Carrier)
    (hZ : T.determinantNorm (A[a] + A[b]) (twoBlockCellPoint F a b Z) = 1) :
    letI := T.topology
    leftFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f
        (blockSum (twoBlockCellPoint F a b Z, (1 : GeneralLinear (A[c]) F.Carrier)) * g) =
      pairFunctional ((pairFunctional ℓ₁ ℓ₂).comp
        (stageEval F T π₁ π₂ (twoBlockCellPoint F a b Z))) ℓ₃
        (stageEval F T π₁₂ π₃ g f) := by
  let := T.topology
  let m := leftCellLevi F (c := c) Z
  have hm : (D_L).leviEmbedding F.Carrier m =
      blockSum (twoBlockCellPoint F a b Z, (1 : GeneralLinear (A[c]) F.Carrier)) :=
    twoBlocks_leviEmbedding _ _ F.Carrier m
  have hδ : (T).leviHalfModulus D_L m = 1 :=
    leviHalfModulus_twoBlocks_eq_one F T _ _ m hZ (map_one _)
  let k := (pairFunctional ℓ₁ ℓ₂).comp (stageEval F T π₁ π₂ (twoBlockCellPoint F a b Z))
  let eval := leftFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f
  let x := stageEval F T π₁₂ π₃ g f
  calc
    eval _ = eval ((D_L).leviEmbedding F.Carrier m * g) :=
      congrArg (fun w => eval (w * g)) hm.symm
    _ = productFunctional (pairFactorFunctional k ℓ₃) x :=
      orderedNestedToFlatWithFactors_eval_of_pullback.{uF, max uF uV, max uF uV}
        F T (B := B_L) (D := D_L) S_L e_L h_L σ₀ hc_L (pairFamily π₁₂ π₃)
        (leftFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃) (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃)
        m g hδ (pairFactorFunctional k ℓ₃)
        (leftInnerForms_pullback.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ Z) f
    _ = pairFunctional k ℓ₃ x :=
      LinearMap.congr_fun (productFunctional_pairFactorFunctional k ℓ₃) x

private abbrev rightInnerForms :=
  letI := T.topology
  orderedRefinementFactorForm F T B_R D_R S_R e_R h_R σ₀
    (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃)

private abbrev rightInnerEval :=
  letI := T.topology
  orderedRefinementInnerEval F T B_R D_R S_R e_R h_R σ₀

set_option maxHeartbeats 1000000 in
private abbrev rightActualFactorEquiv :=
  letI := T.topology
  orderedActualFactorEquiv.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R)
    S_R e_R h_R σ₀ (pairFamily π₁ π₂₃) (rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)

private def rightCellLevi (X : Matrix (Fin (A[c])) (Fin (A[b])) F.Carrier) :
    (D_R).Levi F.Carrier :=
  (twoBlockLeviEquiv (Nat.succ_pos a) (Nat.succ_pos (b + 1 + c)) F.Carrier).symm
    (1, twoBlockCellPoint F b c X)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rightInnerForms_pullback
    (X : Matrix (Fin (A[c])) (Fin (A[b])) F.Carrier) :
    letI := T.topology
    orderedActualFactorForms.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R)
        S_R e_R h_R σ₀ (pairFamily π₁ π₂₃) (rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)
        (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃) (rightCellLevi F (a := a) X) =
      pairFactorFunctional ℓ₁ ((pairFunctional ℓ₂ ℓ₃).comp
        (stageEval F T π₂ π₃ (twoBlockCellPoint F b c X))) := by
  let := T.topology
  let m := rightCellLevi F (a := a) X
  let L := rightInnerForms.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃
  unfold orderedActualFactorForms
  funext i
  fin_cases i
  · apply LinearMap.ext
    intro v
    let Q := oneBlockInductionEquiv T (Nat.succ_pos a) π₁ σ₁.isSmooth
    let τ := fun _ : Fin 1 => σ₁
    let L' := fun _ : Fin 1 => ℓ₁
    let sh := rightSingletonShape (a := a) (b := b) (c := c)
    have hτ : orderedRefinementInnerFamily F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ 0 =
        sh.symm ▸ τ := by funext j; fin_cases j; rfl
    have hforms' : orderedInnerShapeForms F T (B := B_R) (D := D_R) S_R e_R h_R σ₀
        0 sh τ hτ L' = L 0 := by funext j; fin_cases j; rfl
    have hInner := orderedInnerEquiv_symm_functional_eval.{uF, max uF uV, max uF uV} F T
      (B := B_R) (D := D_R) S_R e_R h_R σ₀ 0 sh τ hτ π₁ Q L' (m 0) v
    let y := rightInnerEval.{uF, uV} F T σ₁ σ₂ σ₃ m 0
      (rightActualFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃ 0 v)
    have hchange := congrArg (fun l => productFunctional l y) hforms'.symm
    have he := oneBlockInductionEquiv_functional_eval T (Nat.succ_pos a) π₁ σ₁.isSmooth ℓ₁ (Q.symm v)
    have happly := congrArg ℓ₁ (Q.apply_symm_apply v)
    exact hchange.trans (hInner.trans (he.symm.trans happly))
  · apply LinearMap.ext
    intro v
    let τ := pairSmoothFamily T σ₂ σ₃
    let Q := pairSmoothFamilyProductEquiv.{uF, max uF uV} T (Nat.succ_pos b) (Nat.succ_pos c) σ₂ σ₃
    let sh := rightPairShape (a := a) (b := b) (c := c)
    let L' := bundledPairForms F T σ₂ σ₃ ℓ₂ ℓ₃
    have hτ : orderedRefinementInnerFamily F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ 1 =
        sh.symm ▸ τ := by funext j; fin_cases j <;> rfl
    have hforms' : orderedInnerShapeForms F T (B := B_R) (D := D_R) S_R e_R h_R σ₀
        1 sh τ hτ L' = L 1 := by funext j; fin_cases j <;> rfl
    have hInner := orderedInnerEquiv_symm_functional_eval.{uF, max uF uV, max uF uV} F T
      (B := B_R) (D := D_R) S_R e_R h_R σ₀ 1 sh τ hτ π₂₃ Q L' (m 1) v
    let y := rightInnerEval.{uF, uV} F T σ₁ σ₂ σ₃ m 1
      (rightActualFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃ 1 v)
    have hchange := congrArg (fun l => productFunctional l y) hforms'.symm
    exact hchange.trans (hInner.trans (bundledPair_eval F T σ₂ σ₃ ℓ₂ ℓ₃ (m 1) v))

set_option maxHeartbeats 800000 in
private abbrev rightFlatScalar (f : letI := T.topology; stageSections F T π₁ π₂₃)
    (g : GeneralLinear (A[a] + (A[b] + A[c])) F.Carrier) : ℂ :=
  letI := T.topology
  orderedNestedScalar.{uF, max uF uV, max uF uV} F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ hc_R
    (pairFamily π₁ π₂₃) (rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃)
    (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃) f g

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rightFlatScalar_eval
    (f : letI := T.topology; stageSections F T π₁ π₂₃)
    (g : GeneralLinear (A[a] + (A[b] + A[c])) F.Carrier)
    (X : Matrix (Fin (A[c])) (Fin (A[b])) F.Carrier)
    (hX : T.determinantNorm (A[b] + A[c]) (twoBlockCellPoint F b c X) = 1) :
    letI := T.topology
    rightFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f
        (blockSum ((1 : GeneralLinear (A[a]) F.Carrier), twoBlockCellPoint F b c X) * g) =
      pairFunctional ℓ₁ ((pairFunctional ℓ₂ ℓ₃).comp
        (stageEval F T π₂ π₃ (twoBlockCellPoint F b c X)))
        (stageEval F T π₁ π₂₃ g f) := by
  let := T.topology
  let m := rightCellLevi F (a := a) X
  have hm : (D_R).leviEmbedding F.Carrier m =
      blockSum ((1 : GeneralLinear (A[a]) F.Carrier), twoBlockCellPoint F b c X) :=
    twoBlocks_leviEmbedding _ _ F.Carrier m
  have hδ : (T).leviHalfModulus D_R m = 1 :=
    leviHalfModulus_twoBlocks_eq_one F T _ _ m (map_one _) hX
  let k := (pairFunctional ℓ₂ ℓ₃).comp (stageEval F T π₂ π₃ (twoBlockCellPoint F b c X))
  let eval := rightFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f
  let x := stageEval F T π₁ π₂₃ g f
  calc
    eval _ = eval ((D_R).leviEmbedding F.Carrier m * g) :=
      congrArg (fun w => eval (w * g)) hm.symm
    _ = productFunctional (pairFactorFunctional ℓ₁ k) x :=
      orderedNestedToFlatWithFactors_eval_of_pullback.{uF, max uF uV, max uF uV}
        F T (B := B_R) (D := D_R) S_R e_R h_R σ₀ hc_R (pairFamily π₁ π₂₃)
        (rightFactorEquiv.{uF, uV} F T σ₁ σ₂ σ₃) (threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃)
        m g hδ (pairFactorFunctional ℓ₁ k)
        (rightInnerForms_pullback.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ X) f
    _ = pairFunctional ℓ₁ k x :=
      LinearMap.congr_fun (productFunctional_pairFactorFunctional ℓ₁ k) x

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency.types true in
private theorem flatScalar_regrouping
    (f : letI := T.topology; stageSections F T π₁₂ π₃)
    (g : GeneralLinear ((A[a] + A[b]) + A[c]) F.Carrier) :
    letI := T.topology
    let h := Nat.add_assoc (A[a]) (A[b]) (A[c])
    rightFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃
        (threeBlockJacquetRegrouping.{uF, uV} F T σ₁ σ₂ σ₃ f)
        (GeneralLinear.reindex (finCongr h) g) =
      leftFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f g := by
  let := T.topology
  let := T.generalLinearTopologicalGroup ((A[a] + A[b]) + A[c])
  let := T.generalLinearTopologicalGroup (A[a] + (A[b] + A[c]))
  let h := Nat.add_assoc (A[a]) (A[b]) (A[c])
  let e := GeneralLinear.reindex (R := F.Carrier) (finCongr h)
  let ρ := fun i => (σ₀ i).representation
  let L := leftNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃
  let R := rightNestedToFlat.{uF, uV} F T σ₁ σ₂ σ₃
  let E := T.normalizedProductInducedRankCastEquiv B_L h ρ
  let g' := e g
  let forms := threeFactorForm.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃
  let evalR := fun f' => productFunctional forms
    (Induction.eval ((B_R).parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B_R) (((B_R).blockTensor ρ).comp ((B_R).leviProjection F.Carrier)))
      f' g')
  have hr := congrArg evalR (R.apply_symm_apply (E.symm (L f)))
  have he := congrArg (productFunctional forms)
    (T.normalizedProductInducedRankCastEquiv_symm_eval B_L h ρ (L f) g')
  have hg := congrArg
    (leftFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f) (e.symm_apply_apply g)
  exact hr.trans (he.trans hg)

variable [MeasurableSpace F.Carrier] [MeasurableAdd₂ F.Carrier]
  [MeasurableMul₂ F.Carrier] [MeasurableNeg F.Carrier]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- The two iterated scalar evaluations at the cell points coincide in the
common ordered model, after the shear on their Jacquet coordinates. -/
theorem threeBlockJacquetRegrouping_scalar
    (f : letI := T.topology; stageSections F T π₁₂ π₃)
    (Y : Matrix (Fin (A[c])) (Fin (A[a] + A[b])) F.Carrier)
    (Z : Matrix (Fin (A[b])) (Fin (A[a])) F.Carrier)
    (hZ : T.determinantNorm (A[a] + A[b]) (twoBlockCellPoint F a b Z) = 1)
    (hX : T.determinantNorm (A[b] + A[c])
      (twoBlockCellPoint F b c (threeBlockJacquetChange (Y, Z)).1) = 1) :
    letI := T.topology
    let xz := threeBlockJacquetChange (Y, Z)
    pairFunctional ((pairFunctional ℓ₁ ℓ₂).comp
        (stageEval F T π₁ π₂ (twoBlockCellPoint F a b Z))) ℓ₃
        (stageEval F T π₁₂ π₃ (twoBlockCellPoint F (a + 1 + b) c Y) f) =
      pairFunctional ℓ₁ ((pairFunctional ℓ₂ ℓ₃).comp
          (stageEval F T π₂ π₃ (twoBlockCellPoint F b c xz.1)))
        (stageEval F T π₁ π₂₃ (twoBlockCellPoint F a (b + 1 + c) xz.2)
          (threeBlockJacquetRegrouping.{uF, uV} F T σ₁ σ₂ σ₃ f)) := by
  let := T.topology
  let xz := threeBlockJacquetChange (Y, Z)
  let gL := twoBlockCellPoint F (a + 1 + b) c Y
  let gR := twoBlockCellPoint F a (b + 1 + c) xz.2
  let f' := threeBlockJacquetRegrouping.{uF, uV} F T σ₁ σ₂ σ₃ f
  let point := blockSum (twoBlockCellPoint F a b Z, (1 : GeneralLinear (A[c]) F.Carrier)) * gL
  have hl := leftFlatScalar_eval.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f gL Z hZ
  have hr := rightFlatScalar_eval.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f' gR xz.1 hX
  have h := flatScalar_regrouping.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f point
  have hg := congrArg (rightFlatScalar.{uF, uV} F T σ₁ σ₂ σ₃ ℓ₁ ℓ₂ ℓ₃ f')
    (reindex_threeBlockJacquetPoint Y Z)
  exact hl.symm.trans (h.symm.trans (hg.trans hr))

end Langlands.Shahidi

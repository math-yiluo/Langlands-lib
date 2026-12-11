import Langlands.Representation.NormalizedIntertwining.ThreeBlockFirstPairScaling
import Langlands.Representation.NormalizedIntertwining.ThreeBlockSplitDescent
import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueSegments

/-!
# A scaled operator moving the last of three blocks to the front

Move the last block across the neighboring block by a regular normalized
operator, and then across the first block by a scaled operator. A
factorization of the value of the latter operator gives a factorization of
the value of the composite. The construction uses the length-additive
cocycle and retains the actual scaled family in the second step.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Shahidi Parabolic

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

local notation "T" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T).topology

/-- A scaled rational presentation regular at `s` whose value factors through `X`. -/
def HasScaledPresentationFactoringThrough {N : ℕ} {B : BlockShape N}
    (σ : Equiv.Perm (Fin B.length)) (π : Blocks.{uF, max uF uV} T B)
    (g : (Fin B.length → ℂ) → ℂ) (s : Fin B.length → ℂ)
    (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)) : Prop :=
  ∃ P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
    IsNormalizedPresentation F ψ ν σ π P ∧ Q.IsRegularAt s ∧
    (∀ v, P.denAt v • Q.num v = (Q.denAt v * g v) • P.num v) ∧
    ∃ (d : (induced T B π s).representation.IntertwiningMap X.representation)
      (j : X.representation.IntertwiningMap
        (induced T (permutedShape B σ) (permutedBlocks σ π)
          (permutedParameter σ s)).representation),
      Q.value s = j.comp d

private theorem hasScaledPresentationFactoringThrough_congr
    {N N' : ℕ} (hN : N = N') {B : BlockShape N} {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, max uF uV} T B} {π' : Blocks.{uF, max uF uV} T B'} (hπ : HEq π π')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ')
    {g : (Fin B.length → ℂ) → ℂ} {g' : (Fin B'.length → ℂ) → ℂ} (hg : HEq g g')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    {X' : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N' F.Carrier)} (hX : HEq X X') :
    HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν) σ π g s X →
      HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν) σ' π' g' s' X' := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hX
  exact id

set_option maxHeartbeats 3000000 in
private theorem hasScaledPresentationFactoringThrough_compose
    {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} T B}
    {σ τ : Equiv.Perm (Fin B.length)}
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {s : Fin B.length → ℂ} {g : (Fin B.length → ℂ) → ℂ}
    {X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear N F.Carrier)}
    (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (h₂ : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (B := permutedShape B σ) τ (permutedBlocks σ π) g (permutedParameter σ s) X) :
    HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (τ * σ) π (fun w => g (permutedParameter σ w)) s X := by
  obtain ⟨P₁, hP₁, hreg₁⟩ := h₁
  obtain ⟨P₂, Q₂, hP₂, hreg₂, hrel, d, j, hfactor⟩ := h₂
  have hP := exists_compose_denAt_ne_zero P₁ P₂
  have hQ : ∃ t, P₁.denAt t * Q₂.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hreg₁ hreg₂⟩
  have hQreg : (P₁.compose Q₂ hQ).IsRegularAt s := by
    change (P₁.compose Q₂ hQ).denAt s ≠ 0
    rw [RationalFamily.compose_denAt]
    exact mul_ne_zero hreg₁ hreg₂
  refine ⟨P₁.compose P₂ hP, P₁.compose Q₂ hQ, ?_, hQreg,
    scaledComposeRelation P₁ P₂ Q₂ hP hQ g hrel, d.comp (P₁.value s), j, ?_⟩
  · exact isNormalizedPresentation_compose_of_length_additive integralCocycle
      unnormalizedPresentationExistence_proof inversionPairFactorsExistence hπ hlen hP₁ hP₂ hP
  · rw [RationalFamily.compose_value, hfactor]
    rfl

section ThreeBlocks

variable {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)

local notation "D₁" => twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "R₁" => rightRefinement a b c ha hb hc
local notation "D₂" => twoBlocks (a + c) b (Nat.add_pos_left ha c) hb
local notation "R₂" => rightRefinement a c b ha hc hb

private theorem groupedProduct_heq {N : ℕ} (hN : (a + c) + b = N)
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + c) F.Carrier))
    (C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)) :
    HEq (induced T D₂ (pairSmoothFamily T E C) 0)
      (induced T (spehDiscreteResidueBoundaryShape (a + c) b (Nat.add_pos_left ha c) hb hN)
        (pairSmoothFamily T E C) 0) := by
  subst hN
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem hasScaledPresentationFactoringThrough_firstPair
    {J : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)}
    {C : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)}
    (hJ : ∀ i, Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (hC : Representation.IsIrreducible C.representation ∧ C.IsAdmissible)
    (t : Fin 2 → ℂ) (w : ℂ) (g : (Fin 2 → ℂ) → ℂ)
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + c) F.Carrier))
    (h : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (Equiv.swap 0 1) J g t E) :
    let δ := firstPairStageBlocks ha hc hb J C
    let η := flattenedSmoothFamily F T D₂ R₂ δ
    let ζ := blockDiagonalPermutation D₂ R₂ (firstPairSwapFamily a c b ha hc hb)
    let v := flatParameter D₂ R₂ (firstPairStageParameter ha hc hb t w)
    let Cw := C.twist ((T).determinantComplexPower b w) ((T).isOpen_ker_determinantComplexPower b w)
    HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      ζ η (firstPairStageScalar ha hc hb g) v (induced T D₂ (pairSmoothFamily T E Cw) 0) := by
  obtain ⟨P, Q, hP, hQ, hscale, d, j, hfactor⟩ := h
  unfold HasScaledPresentationFactoringThrough
  with_reducible
    exact exists_scaledFirstPairStage.{uF, uV} (F := F) (ψ := ψ) (ν := ν)
      (J := J) (C := C) ha hc hb hJ hC P Q hP t w hQ g hscale E d j hfactor

set_option maxRecDepth 4096 in
set_option maxHeartbeats 25000000 in
set_option backward.isDefEq.respectTransparency.types true in
/-- In the refinement `(ab)c`, the value moving `c` to the front factors through the product
of a factor of the scaled `(a,c)` swap and the twisted spectator `b`. -/
theorem firstSplit_scaledValueFactors
    (π : Blocks.{uF, max uF uV} T D₁)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb))
    (hπ₁ : Representation.IsIrreducible (π 1).representation ∧ (π 1).IsAdmissible)
    (hρ : ∀ i : Fin 2, Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc))
    (hJ₁0 : J₁ 0 = ρ 0) (hJ₁1 : J₁ 1 = π 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc))
    (hJ₂0 : J₂ 0 = ρ 1) (hJ₂1 : J₂ 1 = π 1)
    (x s : Fin 2 → ℂ)
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0 + x 1, s 1])
    (g : (Fin 2 → ℂ) → ℂ)
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + c) F.Carrier))
    (h₁ : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (Equiv.swap 0 1) J₁ g ![s 0 + x 0, s 1] E) :
    let ξ := flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ)
    let u := affineExponents (flattenOuter R₁)
      (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) s
    let hN : a + c + b = a + b + c := by omega
    let B := spehDiscreteResidueBoundaryShape (a + c) b (Nat.add_pos_left ha c) hb hN
    let w := s 0 + x 1
    let C := (ρ 1).twist ((T).determinantComplexPower b w) ((T).isOpen_ker_determinantComplexPower b w)
    let X := induced T B (pairSmoothFamily T E C) 0
    HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) ξ
      (fun v : Fin 3 → ℂ => g ![v 0, v 2]) u X := by
  intro ξ u hN B w C X
  have h₃ : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm
  let B₃ := threeBlocksOf a b c ha hb hc h₃
  let ρ₃ : Blocks.{uF, max uF uV} T B₃ :=
    Fin.cases (motive := fun i => SmoothRep.{0, uF, max uF uV} ℂ
      (GeneralLinear (B₃.size i) F.Carrier))
      (ρ 0) (Fin.cases (ρ 1) (Fin.cases (π 1) finZeroElim))
  let t : Fin 3 → ℂ := ![s 0 + x 0, w, s 1]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hρ₃ : ∀ i : Fin 3, Representation.IsIrreducible (ρ₃ i).representation ∧ (ρ₃ i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 0
    · exact hρ 1
    · exact hπ₁
  have hinner : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ ρ₃ t :=
    isNormalizedHolomorphicAt_swapLastPair ρ₃ hρ₃ J₂ hJ₂0 hJ₂1 t h₂
  have hJ₁ : ∀ i : Fin 2, Representation.IsIrreducible (J₁ i).representation ∧ (J₁ i).IsAdmissible := by
    intro i
    fin_cases i
    · change Representation.IsIrreducible (J₁ 0).representation ∧ (J₁ 0).IsAdmissible
      rw [hJ₁0]
      exact hρ 0
    · change Representation.IsIrreducible (J₁ 1).representation ∧ (J₁ 1).IsAdmissible
      rw [hJ₁1]
      exact hπ₁
  let δ := firstPairStageBlocks ha hc hb J₁ (ρ 1)
  let η := flattenedSmoothFamily F T D₂ R₂ δ
  let ζ := blockDiagonalPermutation D₂ R₂ (firstPairSwapFamily a c b ha hc hb)
  let v := flatParameter D₂ R₂ (firstPairStageParameter ha hc hb ![s 0 + x 0, s 1] w)
  have hstage : HasScaledPresentationFactoringThrough.{uF, uV} (ψ := ψ) (ν := ν)
      ζ η (firstPairStageScalar ha hc hb g) v (induced T D₂ (pairSmoothFamily T E C) 0) :=
    hasScaledPresentationFactoringThrough_firstPair (J := J₁) (C := ρ 1) ha hb hc
      hJ₁ (hρ 1) ![s 0 + x 0, s 1] w g E h₁
  have hshape : HEq ((D₂).flatten R₂) (permutedShape B₃ σ) :=
    blockShape_heq_of_size hN rfl (fun i => by fin_cases i <;> rfl)
  have hblocks : HEq η (permutedBlocks σ ρ₃) := by
    refine blocks_heq_of_shape_heq T hN hshape rfl _ _ ?_
    intro i
    fin_cases i
    · exact heq_of_eq hJ₁0
    · exact heq_of_eq hJ₁1
    · exact HEq.rfl
  have hp : HEq v (permutedParameter (B := B₃) σ t) :=
    heq_parameter_of_eq (n := 3) (n' := 3) rfl v (permutedParameter (B := B₃) σ t)
      (by intro i; fin_cases i <;> rfl)
  have hζ : HEq ζ τ :=
    heq_perm_of_val (n := 3) (n' := 3) rfl ζ τ (by intro i; fin_cases i <;> rfl)
  have hg : HEq (firstPairStageScalar ha hc hb g) (fun v : Fin 3 → ℂ => g ![v 0, v 1]) := by
    apply heq_of_eq
    funext y
    change g (unflatParameter D₂ R₂ y 0) = g ![y (0 : Fin 3), y (1 : Fin 3)]
    apply congrArg g
    funext i
    fin_cases i <;> rfl
  have hX : HEq (induced T D₂ (pairSmoothFamily T E C) 0) X :=
    groupedProduct_heq ha hb hN E C
  have houter := hasScaledPresentationFactoringThrough_congr (ψ := ψ) (ν := ν)
    hN hshape hblocks hζ hg hp hX hstage
  have hlen : permutationInversionCount 3 (τ * σ) =
      permutationInversionCount 3 τ + permutationInversionCount 3 σ := by decide
  have hcomp := hasScaledPresentationFactoringThrough_compose hρ₃ hlen hinner houter
  have hshape' : HEq B₃ ((D₁).flatten R₁) :=
    blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
  have hblocks' : HEq ρ₃ ξ := by
    refine blocks_heq_of_shape_heq T rfl hshape' rfl _ _ ?_
    intro i
    fin_cases i <;> exact HEq.rfl
  have hperm' : HEq (τ * σ) (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) :=
    heq_perm_of_val (n := 3) (n' := 3) rfl (τ * σ)
      (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1)) (by intro i; fin_cases i <;> rfl)
  have ht' : HEq t u := by
    refine heq_parameter_of_eq (n := 3) (n' := 3) rfl t u ?_
    intro i
    fin_cases i
    · rfl
    · rfl
    · change s 1 + 0 = s 1
      exact add_zero _
  have hg' : HEq (fun y : Fin 3 → ℂ =>
      let z : Fin 3 → ℂ := permutedParameter (B := B₃) σ y
      g ![z 0, z 1])
      (fun y : Fin 3 → ℂ => g ![y 0, y 2]) := by
    apply heq_of_eq
    funext y
    rfl
  exact hasScaledPresentationFactoringThrough_congr rfl hshape' hblocks' hperm'
    hg' ht' HEq.rfl hcomp

end ThreeBlocks

end Langlands.NormalizedIntertwining

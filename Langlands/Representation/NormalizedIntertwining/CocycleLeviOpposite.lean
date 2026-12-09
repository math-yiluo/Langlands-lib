import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentPairTransport
import Langlands.Representation.NormalizedIntertwining.CocycleGammaRefinement
import Langlands.Representation.NormalizedIntertwining.CocycleIdentity
import Langlands.Representation.Shahidi.TensorBridge

/-! # The coefficient relation of the opposite two-block intertwiner

The intertwiner on the swapped two-block shape is moved, along the equality of ranks
`(m + 1) + (n + 1) = (n + 1) + (m + 1)`, to an intertwiner of the exchanged pair on its own
two-block shape; the coefficient relation of the exchanged pair then gives the relation for
the opposite intertwiner. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory Plancherel RankinSelberg

universe uF uV

section Identity

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N}

/-- The inverse of the identity map whose target is indexed by a permutation equal to `1`. -/
def inducedIdentityInv (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1) :
    induced T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s) →ₗ[ℂ]
      induced T B π s := by
  subst σ
  exact LinearMap.id

/-- `inducedIdentityInv` is a left inverse of `inducedIdentity`. -/
theorem inducedIdentityInv_inducedIdentity (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)
    {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1) (f : induced T B π s) :
    inducedIdentityInv π s hσ (inducedIdentity π s hσ f) = f := by
  subst σ
  rfl

/-- Values of the inverse identity map, reindexed by the permutation, are the values of the
given vector. -/
theorem tensorReindex_inducedEval_inducedIdentityInv (π : Blocks.{uF, uV} T B)
    (s : Fin B.length → ℂ) {σ : Equiv.Perm (Fin B.length)} (hσ : σ = 1)
    (x : induced T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ s))
    (g : GeneralLinear N F.Carrier) :
    tensorReindex π σ (inducedEval (inducedIdentityInv π s hσ x) g) = inducedEval x g := by
  subst σ
  change PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) (Equiv.refl _) _ = _
  rw [PiTensorProduct.reindex_refl]
  rfl

/-- Flat transport does not change values on the maximal compact subgroup. -/
theorem inducedEval_extendParameter_of_mem {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
    (f : induced T B π s) (t : Fin B.length → ℂ) {k : GeneralLinear N F.Carrier}
    (hk : k ∈ maximalCompact T N) :
    inducedEval (extendParameter f t) k = inducedEval f k := by
  rw [inducedEval_extendParameter, iwasawaTwist_of_mem _ hk, Units.val_one, one_smul]

/-- The exchanged parameter `(t 1, t 0)` of a two-block parameter `t`. -/
def exchangedParameter (t : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => t (Equiv.swap (0 : Fin 2) 1 i)

end Identity

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance leviOppositeTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance leviOppositeValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance leviOppositeLocalField : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance leviOppositeT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance leviOppositeSecondCountable : SecondCountableTopology F.Carrier :=
  F.canonicalTopologicalData.secondCountableTopology
local instance leviOppositeMeasurableSpace : MeasurableSpace F.Carrier := borel F.Carrier
local instance leviOppositeBorelSpace : BorelSpace F.Carrier := ⟨rfl⟩
local instance leviOppositeNonarchimedeanGroup (r : ℕ) :
    NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean r

variable {m n : ℕ}
    (π₀ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
    (π₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) (Nat.succ_pos m) (Nat.succ_pos n)
local notation "B₁" => Shahidi.twoBlocks (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m)
local notation "π" => Classification.twoBlockFactors (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
local notation "π'" => Classification.twoBlockFactors (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
local notation "τ" => (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))

attribute [local irreducible] balancedTwoBlockParameter

variable (m n) in
/-- The exchanged two-block shape is the rank transport of the swapped shape. -/
theorem exchangedShape_eq :
    B₁ = (permutedShape B₀ τ).rankCast (Nat.add_comm (n + 1) (m + 1)).symm :=
  BlockShape.ext_of_size rfl fun i => by fin_cases i <;> rfl

/-- The exchanged blocks are the rank transport of the swapped blocks. -/
theorem exchangedBlocks_eq :
    ((exchangedShape_eq m n) ▸ π' :
      Blocks.{uF, uV} T₀ ((permutedShape B₀ τ).rankCast (Nat.add_comm (n + 1) (m + 1)).symm)) =
      permutedBlocks (T := T₀) (B := B₀) τ π :=
  castBlocks_eq_of_heq T₀ _ fun k => by fin_cases k <;> rfl

variable (m n) in
/-- The transposition of the exchanged shape is the rank transport of the transposition of
the swapped shape. -/
theorem exchangedSwap_eq :
    ((exchangedShape_eq m n) ▸ (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) :
      Equiv.Perm (Fin ((permutedShape B₀ τ).rankCast
        (Nat.add_comm (n + 1) (m + 1)).symm).length)) = τ := by
  ext a
  rw [castBlockPermutation_apply]
  fin_cases a <;> rfl

/-- The coefficient transport of the rank transport. -/
abbrev exchangedTensorEquiv :
    BlockTensor T₀ B₁ π' ≃ₗ[ℂ] BlockTensor T₀ (permutedShape B₀ τ) (permutedBlocks τ π) :=
  blockTensorRankShapeEquiv (permutedShape B₀ τ) (Nat.add_comm (n + 1) (m + 1))
    (exchangedShape_eq m n) (exchangedBlocks_eq π₀ π₁)

set_option maxHeartbeats 1500000 in
/-- The source coefficient equivalence of the exchanged pair, read through the rank transport
and the reindexing by the transposition, is the flip of the source coefficient equivalence. -/
theorem exchangedTensorEquiv_symm_reindex (z y : ℂ) (u : BlockTensor T₀ B₀ π) :
    balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
        ((exchangedTensorEquiv π₀ π₁).symm (tensorReindex π τ u)) =
      Shahidi.pairFlip (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
        π₀ π₁ z u) := by
  let L₁ := (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
      y).toLinearMap ∘ₗ (exchangedTensorEquiv π₀ π₁).symm.toLinearMap ∘ₗ
    (tensorReindex π τ).toLinearMap
  let L₂ := Shahidi.pairFlip.toLinearMap ∘ₗ
    (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z).toLinearMap
  have hL : L₁ = L₂ := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    let v₂ : ∀ i, permutedBlocks (T := T₀) (B := B₀) τ π i := fun i => v (Equiv.symm τ i)
    have hr : tensorReindex π τ (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ v₂ :=
      PiTensorProduct.reindex_tprod (R := ℂ) τ v
    let v₃ : ∀ a, π' a := Fin.cases (v 1) (Fin.cases (v 0) finZeroElim)
    have hb : exchangedTensorEquiv π₀ π₁ (PiTensorProduct.tprod ℂ v₃) =
        PiTensorProduct.tprod ℂ v₂ :=
      blockTensorRankShapeEquiv_tprod _ _ _ _ v₃ v₂ fun a => by fin_cases a <;> rfl
    change balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
        ((exchangedTensorEquiv π₀ π₁).symm (tensorReindex π τ (PiTensorProduct.tprod ℂ v))) =
      Shahidi.pairFlip (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
        π₀ π₁ z (PiTensorProduct.tprod ℂ v))
    rw [hr, ← hb, LinearEquiv.symm_apply_apply,
      balancedShahidiSourceTensorEquiv_tprod, balancedShahidiSourceTensorEquiv_tprod]
    exact (Shahidi.pairFlip_pairTensor (v 0) (v 1)).symm
  exact LinearMap.congr_fun hL u

/-- The difference of the exponents of the exchanged parameter is minus that of `t`. -/
theorem exchangedParameter_sub (t : Fin 2 → ℂ) :
    -(t 0 - t 1) = exchangedParameter t 0 -
      exchangedParameter t 1 := by
  simp only [exchangedParameter, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

/-- The rank swap undoes the rank cast of the maximal compact subgroup. -/
theorem swapRank_maximalCompactRankCast (k : maximalCompact T₀ (m + 1 + (n + 1))) :
    Shahidi.swapRank (m + 1) (n + 1) F.Carrier
      (maximalCompactRankCast (Nat.add_comm (n + 1) (m + 1)).symm k).val = k.val := by
  rw [maximalCompactRankCast_val]
  exact Units.ext (Matrix.ext fun _ _ => rfl)

/-- The vector of Shahidi's source induction of the exchanged pair attached to a vector of the
swapped two-block induction at the parameter `σ t`: the flat transport to the permuted
balanced parameter, read in Shahidi's target induction, precomposed with the rank swap. -/
def exchangedShahidiVector (t : Fin 2 → ℂ)
    (g : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ t)) :
    F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m)
      (exchangedParameter t 0 -
        exchangedParameter t 1)
      π₁.representation π₀.representation :=
  cast (congrArg (fun y => F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n)
      (Nat.succ_pos m) y π₁.representation π₀.representation) (exchangedParameter_sub t))
    (F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos m) (Nat.succ_pos n) (t 0 - t 1)
      π₀.representation π₁.representation
      (balancedShahidiTargetEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ (t 0 - t 1)
        (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₀) τ π)
          (permutedParameter (B := B₀) τ t)
          (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (t 0 - t 1))) g)))

/-- The vector of the exchanged two-block induction at the parameter `σ t` attached to a vector
of the swapped two-block induction at `σ t`. -/
def exchangedVector (t : Fin 2 → ℂ)
    (g : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ t)) :
    induced T₀ B₁ π' (exchangedParameter t) :=
  extendParameterEquiv π' (balancedTwoBlockParameter
      (exchangedParameter t 0 -
        exchangedParameter t 1))
    (exchangedParameter t)
    ((balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ _).toLinearEquiv.symm
      (exchangedShahidiVector π₀ π₁ t g))

set_option maxHeartbeats 2500000 in
/-- On the maximal compact subgroup, the exchanged vector is the rank transport of the given
vector. -/
theorem exchangedVector_compactRestriction (t : Fin 2 → ℂ)
    (g : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ t))
    (k : maximalCompact T₀ (m + 1 + (n + 1))) :
    exchangedTensorEquiv π₀ π₁ (compactRestriction (exchangedVector π₀ π₁ t g)
        (maximalCompactRankCast (Nat.add_comm (n + 1) (m + 1)).symm k)) =
      compactRestriction g k := by
  set y := exchangedParameter t 0 -
    exchangedParameter t 1 with hy
  set x := maximalCompactRankCast (Nat.add_comm (n + 1) (m + 1)).symm k with hx
  rw [← LinearEquiv.eq_symm_apply]
  apply (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y).injective
  obtain ⟨u₀, hu₀⟩ := (tensorReindex π τ).surjective (compactRestriction g k)
  rw [← hu₀, exchangedTensorEquiv_symm_reindex π₀ π₁ (t 0 - t 1) y u₀]
  have h₁ : compactRestriction (exchangedVector π₀ π₁ t g) x =
      inducedEval ((balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
        y).toLinearEquiv.symm (exchangedShahidiVector π₀ π₁ t g)) x.val := by
    refine (inducedEval_extendParameter _ _ _).trans ?_
    rw [iwasawaTwist_of_mem _ x.property, Units.val_one, one_smul]
  have h₂ := balancedShahidiSourceEquiv_eval T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
    ((balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
      y).toLinearEquiv.symm (exchangedShahidiVector π₀ π₁ t g)) x.val
  rw [h₁, ← h₂]
  have h₃ : balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
      ((balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
        y).toLinearEquiv.symm (exchangedShahidiVector π₀ π₁ t g)) =
      exchangedShahidiVector π₀ π₁ t g :=
    (balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
      y).toLinearEquiv.apply_symm_apply _
  rw [h₃]
  refine (shahidiSourceEval_cast π₀ π₁ (exchangedParameter_sub t) _ _).trans ?_
  refine (balancedShahidiTargetEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (t 0 - t 1) _ _).trans ?_
  rw [swapRank_maximalCompactRankCast]
  have h₄ : inducedEval (extendParameter g
      (permutedParameter (B := B₀) τ (balancedTwoBlockParameter (t 0 - t 1)))) k.val =
      tensorReindex π τ u₀ := by
    rw [inducedEval_extendParameter, iwasawaTwist_of_mem _ k.property, Units.val_one, one_smul]
    exact hu₀.symm
  refine (congrArg (balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (t 0 - t 1)) h₄).trans ?_
  exact balancedShahidiTargetTensorEquiv_reindex T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (t 0 - t 1) u₀

/-- A Jacquet functional of the exchanged pair applied to a vector moved along an equality of
parameters. -/
theorem exchangedFunctional_cast (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    {a b : ℂ} (h : a = b)
    (X : F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos n) (Nat.succ_pos m) a
      π₁.representation π₀.representation) :
    (J' b).val (cast (congrArg (fun y => F.canonicalTopologicalData.ShahidiSourceSpace
      (Nat.succ_pos n) (Nat.succ_pos m) y π₁.representation π₀.representation) h) X) =
      (J' a).val X := by
  subst h
  rfl

set_option maxHeartbeats 1500000 in
/-- The source functional of the exchanged pair on the exchanged vector is the target
functional of the original pair. -/
theorem leviSourceFunctional_exchangedVector (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (t : Fin 2 → ℂ)
    (g : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ t)) :
    leviSourceFunctional π₁ π₀ ψ J' (exchangedParameter t) (exchangedVector π₀ π₁ t g) =
      leviTargetFunctional π₀ π₁ ψ J' t g := by
  unfold leviSourceFunctional exchangedVector
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [extendParameterEquiv_comp_apply, extendParameterEquiv_refl_apply]
  have h := (balancedShahidiSourceEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
    (exchangedParameter t 0 - exchangedParameter t 1)).toLinearEquiv.apply_symm_apply
      (exchangedShahidiVector π₀ π₁ t g)
  exact (congrArg (J' (exchangedParameter t 0 - exchangedParameter t 1)).val h).trans
    (exchangedFunctional_cast π₀ π₁ ψ J' (exchangedParameter_sub t) _)

set_option maxHeartbeats 1500000 in
/-- A vector of Shahidi's source induction is determined by its values on the maximal compact
subgroup. -/
theorem shahidiSourceVector_ext (z : ℂ)
    {W₁ W₂ : F.canonicalTopologicalData.ShahidiSourceSpace (Nat.succ_pos m) (Nat.succ_pos n) z
      π₀.representation π₁.representation}
    (h : ∀ k : maximalCompact T₀ (m + 1 + (n + 1)),
      F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z
          π₀.representation π₁.representation W₁ k.val =
        F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) z
          π₀.representation π₁.representation W₂ k.val) :
    W₁ = W₂ := by
  let e := balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
  apply e.symm.injective
  apply compactRestriction_injective («π» := π) (balancedTwoBlockParameter z)
  funext k
  apply (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z).injective
  have h₁ := balancedShahidiSourceEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
    (e.symm W₁) k.val
  have h₂ := balancedShahidiSourceEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z
    (e.symm W₂) k.val
  change _ = _ at h₁ h₂
  rw [e.apply_symm_apply W₁] at h₁
  rw [e.apply_symm_apply W₂] at h₂
  exact h₁.symm.trans ((h k).trans h₂)

set_option maxHeartbeats 1500000 in
/-- The coefficient identity behind the comparison of the two functionals: if the transposed
rank transport of the exchanged-pair coefficient `c` is the doubly transposed coefficient `u`,
the target coefficient equivalence of the exchanged pair on `c` is the source coefficient
equivalence on `u`. -/
theorem exchangedTargetTensor_eq (z y : ℂ)
    (c : BlockTensor T₀ (permutedShape B₁ τ) (permutedBlocks (T := T₀) (B := B₁) τ π'))
    (u : BlockTensor T₀ B₀ π)
    (h : tensorReindex (permutedBlocks (T := T₀) (B := B₀) τ π) τ
        (exchangedTensorEquiv π₀ π₁ ((tensorReindex π' τ).symm c)) =
      tensorReindex (permutedBlocks (T := T₀) (B := B₀) τ π) τ (tensorReindex π τ u)) :
    balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y c =
      balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁ z u := by
  obtain ⟨a, rfl⟩ := (tensorReindex π' τ).surjective c
  rw [LinearEquiv.symm_apply_apply] at h
  have hu := (tensorReindex (permutedBlocks (T := T₀) (B := B₀) τ π) τ).injective h
  have hsr := exchangedTensorEquiv_symm_reindex π₀ π₁ z y u
  rw [← hu, LinearEquiv.symm_apply_apply] at hsr
  rw [balancedShahidiTargetTensorEquiv_reindex, hsr, Shahidi.pairFlip_pairFlip]

set_option maxHeartbeats 2000000 in
/-- Two reindexings by the transposition of the values of the inverse identity map of its
square give back the values on the maximal compact subgroup of the original vector. -/
theorem tensorReindex_swap_inducedIdentityInv (t : Fin 2 → ℂ)
    (Y : induced T₀ (permutedShape (permutedShape B₀ τ) τ)
      (permutedBlocks (T := T₀) (B := permutedShape B₀ τ) τ
        (permutedBlocks (T := T₀) (B := B₀) τ π))
      (permutedParameter (B := permutedShape B₀ τ) τ (permutedParameter (B := B₀) τ t)))
    (k : maximalCompact T₀ (m + 1 + (n + 1))) :
    tensorReindex (permutedBlocks (T := T₀) (B := B₀) τ π) τ (tensorReindex π τ
        (inducedEval (inducedIdentityInv (σ := τ * τ) π t (Equiv.swap_mul_self (0 : Fin 2) 1) Y)
          k.val)) =
      compactRestriction Y k :=
  (PiTensorProduct.reindex_reindex τ τ _).trans
    (tensorReindex_inducedEval_inducedIdentityInv (σ := τ * τ) π t
      (Equiv.swap_mul_self (0 : Fin 2) 1) Y k.val)

set_option maxHeartbeats 2500000 in
/-- The target functional of the exchanged pair on a vector `X` equals the source functional of
the original pair on a vector `Y` of the doubly swapped induction (read through the identity of
the square of the transposition), when the values of `Y` on the maximal compact subgroup are
the rank transports of those of `X`. -/
theorem leviTargetFunctional_exchanged (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (t : Fin 2 → ℂ)
    (X : induced T₀ (permutedShape B₁ τ) (permutedBlocks (T := T₀) (B := B₁) τ π')
      (permutedParameter (B := B₁) τ (exchangedParameter t)))
    (Y : induced T₀ (permutedShape (permutedShape B₀ τ) τ)
      (permutedBlocks (T := T₀) (B := permutedShape B₀ τ) τ
        (permutedBlocks (T := T₀) (B := B₀) τ π))
      (permutedParameter (B := permutedShape B₀ τ) τ (permutedParameter (B := B₀) τ t)))
    (hK : ∀ k : maximalCompact T₀ (m + 1 + (n + 1)),
      tensorReindex (permutedBlocks (T := T₀) (B := B₀) τ π) τ (exchangedTensorEquiv π₀ π₁
        ((tensorReindex π' τ).symm (compactRestriction X
          (maximalCompactRankCast (Nat.add_comm (n + 1) (m + 1)).symm k)))) =
        compactRestriction Y k) :
    leviTargetFunctional π₁ π₀ ψ J (exchangedParameter t) X =
      leviSourceFunctional π₀ π₁ ψ J t
        (inducedIdentityInv (σ := τ * τ) π t (Equiv.swap_mul_self (0 : Fin 2) 1) Y) := by
  set y := exchangedParameter t 0 - exchangedParameter t 1 with hy
  have h' : -y = t 0 - t 1 := by rw [hy, ← exchangedParameter_sub, neg_neg]
  let Z := inducedIdentityInv (σ := τ * τ) π t (Equiv.swap_mul_self (0 : Fin 2) 1) Y
  let V := F.canonicalTopologicalData.shahidiTargetSwap (Nat.succ_pos n) (Nat.succ_pos m) y
    π₁.representation π₀.representation
    (balancedShahidiTargetEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
      (extendParameterEquiv (permutedBlocks (T := T₀) (B := B₁) τ π')
        (permutedParameter (B := B₁) τ (exchangedParameter t))
        (permutedParameter (B := B₁) τ (balancedTwoBlockParameter y)) X))
  have hL : leviTargetFunctional π₁ π₀ ψ J (exchangedParameter t) X = (J (-y)).val V := rfl
  rw [hL, ← exchangedFunctional_cast π₁ π₀ ψ J h' V]
  change _ = (J (t 0 - t 1)).val (balancedShahidiSourceEquiv T₀ (Nat.succ_pos m) (Nat.succ_pos n)
    π₀ π₁ (t 0 - t 1) (extendParameterEquiv π t (balancedTwoBlockParameter (t 0 - t 1)) Z))
  congr 1
  apply shahidiSourceVector_ext π₀ π₁ (t 0 - t 1)
  intro k
  obtain ⟨x, hx⟩ : ∃ x, x = maximalCompactRankCast (Nat.add_comm (n + 1) (m + 1)).symm k :=
    ⟨_, rfl⟩
  have hxk : Shahidi.swapRank (n + 1) (m + 1) F.Carrier k.val = x.val := by
    rw [hx, maximalCompactRankCast_val]
    rfl
  have hV : F.canonicalTopologicalData.shahidiSourceEval (Nat.succ_pos m) (Nat.succ_pos n) (-y)
      π₀.representation π₁.representation V k.val =
      balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y
        (compactRestriction X x) := by
    refine (balancedShahidiTargetEquiv_eval T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀ y _ _).trans
      ?_
    rw [hxk]
    exact congrArg (balancedShahidiTargetTensorEquiv T₀ (Nat.succ_pos n) (Nat.succ_pos m) π₁ π₀
      y) (inducedEval_extendParameter_of_mem X _ x.property)
  have hZk : inducedEval (extendParameter Z (balancedTwoBlockParameter (t 0 - t 1))) k.val =
      inducedEval Z k.val :=
    inducedEval_extendParameter_of_mem Z _ k.property
  refine (shahidiSourceEval_cast π₁ π₀ h' V k.val).trans (hV.trans ?_)
  refine Eq.trans ?_ (balancedShahidiSourceEquiv_eval T₀ (Nat.succ_pos m) (Nat.succ_pos n) π₀ π₁
    (t 0 - t 1) _ k.val).symm
  refine Eq.trans ?_ (congrArg (balancedShahidiSourceTensorEquiv T₀ (Nat.succ_pos m)
    (Nat.succ_pos n) π₀ π₁ (t 0 - t 1)) hZk).symm
  refine exchangedTargetTensor_eq π₀ π₁ (t 0 - t 1) y (compactRestriction X x)
    (inducedEval Z k.val) ?_
  subst hx
  exact (hK k).trans (tensorReindex_swap_inducedIdentityInv π₀ π₁ t Y k).symm

/-- The two-block parameter `σ t`, read on the exchanged shape, is the exchanged parameter. -/
theorem exchangedParameter_cast (t : Fin 2 → ℂ) :
    ((exchangedShape_eq m n) ▸ exchangedParameter t :
      Fin ((permutedShape B₀ τ).rankCast (Nat.add_comm (n + 1) (m + 1)).symm).length → ℂ) =
      permutedParameter (B := B₀) τ t := by
  funext a
  rw [castBlockParameter_apply]
  fin_cases a <;> rfl

/-- The difference of the exponents of the exchanged parameter is `t 1 - t 0`. -/
theorem exchangedParameter_sub_swap (t : Fin 2 → ℂ) :
    exchangedParameter t 0 - exchangedParameter t 1 = t 1 - t 0 := by
  simp only [exchangedParameter, Equiv.swap_apply_left, Equiv.swap_apply_right]

set_option maxHeartbeats 2500000 in
/-- The coefficient relation of the opposite intertwiner `M₂` of the swapped two-block
induction, obtained from a coefficient relation of every unnormalized presentation of the
intertwiner of the exchanged pair: the presentation `M₂` is moved to the exchanged pair along
the equality of ranks, the source functional of the exchanged pair on the exchanged vector is
the target functional of the original pair, and the target functional of the exchanged pair is
the source functional of the original pair read through the identity of the square of the
transposition. -/
theorem leviOppositeCoefficientEquation (ψ : UnitaryAdditiveCharacter F.Carrier)
    (J : ∀ z : ℂ, glFunctionals ψ (m + 1 + n)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos m) (Nat.succ_pos n) z
        π₀.representation π₁.representation))
    (J' : ∀ z : ℂ, glFunctionals ψ (n + 1 + m)
      (F.canonicalTopologicalData.shahidiSource (Nat.succ_pos n) (Nat.succ_pos m) z
        π₁.representation π₀.representation))
    (μ : Measure F.Carrier)
    (M₂ : RationalFamily (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedBlocks (T := T₀) (B := permutedShape B₀ τ) τ
        (permutedBlocks (T := T₀) (B := B₀) τ π)) id
      (permutedParameter (B := permutedShape B₀ τ) τ))
    (hM₂ : IsUnnormalizedPresentation μ τ (permutedBlocks (T := T₀) (B := B₀) τ π) M₂)
    (k : ℂ) (Pa Pb : Polynomial ℂ)
    (hex : ∀ P : RationalFamily π' (permutedBlocks (T := T₀) (B := B₁) τ π') id
        (permutedParameter (B := B₁) τ), IsUnnormalizedPresentation μ τ π' P →
      ∀ t' : Fin 2 → ℂ, P.IsRegularAt t' → ∀ f : induced T₀ B₁ π' t',
        k * Pa.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
            (t' 0 - t' 1)) * leviTargetFunctional π₁ π₀ ψ J t' (P.value t' f) =
          Pb.eval (spectralPoint F.canonicalTopologicalData.residueCardinality
            (t' 0 - t' 1)) * leviSourceFunctional π₁ π₀ ψ J' t' f)
    (t : Fin 2 → ℂ) (ht : M₂.IsRegularAt (permutedParameter (B := B₀) τ t))
    (g : induced T₀ (permutedShape B₀ τ) (permutedBlocks (T := T₀) (B := B₀) τ π)
      (permutedParameter (B := B₀) τ t)) :
    k * Pa.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 1 - t 0)) *
        leviSourceFunctional π₀ π₁ ψ J t
          (inducedIdentityInv (σ := τ * τ) π t (Equiv.swap_mul_self (0 : Fin 2) 1)
            (M₂.value (permutedParameter (B := B₀) τ t) g)) =
      Pb.eval (spectralPoint F.canonicalTopologicalData.residueCardinality (t 1 - t 0)) *
        leviTargetFunctional π₀ π₁ ψ J' t g := by
  obtain ⟨P', hP', hrel⟩ := exists_unnormalizedPresentation_rankShape
    (Nat.add_comm (n + 1) (m + 1)) (exchangedShape_eq m n) (exchangedBlocks_eq π₀ π₁)
    (exchangedSwap_eq m n) μ M₂ hM₂
  obtain ⟨hreg, hval⟩ := hrel (exchangedParameter t) (permutedParameter (B := B₀) τ t)
    (exchangedParameter_cast t)
  have hK := hval (exchangedVector π₀ π₁ t g) g (exchangedVector_compactRestriction π₀ π₁ t g)
  have h₂ := leviTargetFunctional_exchanged π₀ π₁ ψ J t
    (P'.value (exchangedParameter t) (exchangedVector π₀ π₁ t g))
    (M₂.value (permutedParameter (B := B₀) τ t) g) hK
  have h₁ := leviSourceFunctional_exchangedVector π₀ π₁ ψ J' t g
  have he := hex P' hP' (exchangedParameter t) (hreg.mpr ht) (exchangedVector π₀ π₁ t g)
  rw [h₂, h₁, exchangedParameter_sub_swap] at he
  exact he

end Padic

end Langlands.NormalizedIntertwining

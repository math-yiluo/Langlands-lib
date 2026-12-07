import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTensor
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentWeakIntegral
import Langlands.Representation.Induction.RankCast

/-! # The standard two-block model of the merged section -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory Parabolic RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

private abbrev castBlocks {n : ℕ} {S R : BlockShape n} (h : S = R)
    (π : Blocks.{uF, uV} T S) : Blocks.{uF, uV} T R := h ▸ π

private abbrev castParameter {n : ℕ} {S R : BlockShape n} (h : S = R)
    (s : Fin S.length → ℂ) : Fin R.length → ℂ := h ▸ s

private theorem castBlocks_apply_heq {n : ℕ} {S R : BlockShape n} (h : S = R)
    (π : Blocks.{uF, uV} T S) (a : Fin R.length) :
    HEq (castBlocks h π a) (π (Fin.cast (congrArg BlockShape.length h.symm) a)) := by
  cases h
  rfl

private theorem castParameter_apply {n : ℕ} {S R : BlockShape n} (h : S = R)
    (s : Fin S.length → ℂ) (a : Fin R.length) :
    castParameter h s a = s (Fin.cast (congrArg BlockShape.length h.symm) a) := by
  cases h
  rfl

private def blockTensorShapeEquiv {n : ℕ} {S R : BlockShape n} (h : S = R)
    (π : Blocks.{uF, uV} T S) :
    letI := T.topology
    BlockTensor T S π ≃ₗ[ℂ] BlockTensor T R (castBlocks h π) := by
  cases h
  exact LinearEquiv.refl _ _

private def blockTensorShapeEntries {n : ℕ} {S R : BlockShape n} (h : S = R)
    {π : Blocks.{uF, uV} T S} (v : ∀ a, π a) : ∀ a, castBlocks h π a := by
  cases h
  exact v

private theorem blockTensorShapeEntries_apply_heq {n : ℕ} {S R : BlockShape n} (h : S = R)
    {π : Blocks.{uF, uV} T S} (v : ∀ a, π a) (a : Fin R.length) :
    HEq (blockTensorShapeEntries h v a)
      (v (Fin.cast (congrArg BlockShape.length h.symm) a)) := by
  cases h
  rfl

private theorem blockTensorShapeEquiv_tprod {n : ℕ} {S R : BlockShape n} (h : S = R)
    {π : Blocks.{uF, uV} T S} (v : ∀ a, π a) :
    blockTensorShapeEquiv h π (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (blockTensorShapeEntries h v) := by
  cases h
  rfl

/-- Coefficient transport along equalities of the rank, shape and inducing blocks. -/
def blockTensorRankShapeEquiv {m n : ℕ} (Q : BlockShape n) (h : m = n)
    {S : BlockShape m} (hS : S = Q.rankCast h.symm)
    {π : Blocks.{uF, uV} T S} {ρ : Blocks.{uF, uV} T Q}
    (hρ : castBlocks hS π = ρ) :
    BlockTensor T S π ≃ₗ[ℂ] BlockTensor T Q ρ := by
  subst S
  subst ρ
  exact LinearEquiv.refl _ _

/-- Coefficient transport acts factorwise on a pure tensor. -/
theorem blockTensorRankShapeEquiv_tprod {m n : ℕ} (Q : BlockShape n) (h : m = n)
    {S : BlockShape m} (hS : S = Q.rankCast h.symm)
    {π : Blocks.{uF, uV} T S} {ρ : Blocks.{uF, uV} T Q}
    (hρ : castBlocks hS π = ρ) (v : ∀ a, π a) (w : ∀ a, ρ a)
    (hw : ∀ a, HEq (w a) (v (Fin.cast (congrArg BlockShape.length hS.symm) a))) :
    blockTensorRankShapeEquiv Q h hS hρ (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ w := by
  subst S
  subst ρ
  have hv : w = v := funext fun a => eq_of_heq (hw a)
  subst w
  rfl

private def inducedRankShapeEquiv {m n : ℕ} (Q : BlockShape n) (h : m = n)
    {S : BlockShape m} (hS : S = Q.rankCast h.symm)
    (π : Blocks.{uF, uV} T S) (s : Fin S.length → ℂ) :
    letI := T.topology
    let π' : Blocks.{uF, uV} T (Q.rankCast h.symm) := castBlocks hS π
    let s' := castParameter hS s
    Representation.Equiv
      ((induced T Q π' s').representation.comp
        (reindex (R := F.Carrier) (finCongr h)).toMonoidHom)
      (induced T S π s).representation := by
  subst S
  let := T.topology
  exact T.normalizedProductInducedRankCastEquiv (Q.rankCast h.symm) h
    (fun b => (twistedBlocks T Q π s b).representation)

private theorem inducedRankShapeEquiv_eval {m n : ℕ} (Q : BlockShape n) (h : m = n)
    {S : BlockShape m} (hS : S = Q.rankCast h.symm)
    (π : Blocks.{uF, uV} T S) (s : Fin S.length → ℂ) :
    letI := T.topology
    let π' : Blocks.{uF, uV} T (Q.rankCast h.symm) := castBlocks hS π
    let s' := castParameter hS s
    ∀ (f : induced T Q π' s') (g : GeneralLinear m F.Carrier),
      inducedEval (T := T) (B := S) (π := π) (s := s) (inducedRankShapeEquiv Q h hS π s f) g =
        (blockTensorShapeEquiv hS π).symm
          (inducedEval (T := T) (B := Q) (π := π') (s := s') f (reindex (finCongr h) g)) := by
  subst S
  intro π' s' f g
  rfl

private theorem twist_rankCast {d e : ℕ} (h : d = e)
    (ρ : letI := T.topology
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear d F.Carrier))
    (z : ℂ) :
    letI := T.topology
    (h ▸ SmoothRep.twist (T.determinantComplexPower d z)
        (T.isOpen_ker_determinantComplexPower d z) ρ :
      SmoothRep.{0, uF, uV} ℂ (GeneralLinear e F.Carrier)) =
      SmoothRep.twist (T.determinantComplexPower e z)
        (T.isOpen_ker_determinantComplexPower e z) (h ▸ ρ) := by
  cases h
  rfl

private abbrev externalObject {d : ℕ} (S : BlockShape d) (ρ : Blocks.{uF, uV} T S) :
    letI := T.topology
    SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier) :=
  letI := T.topology
  FiniteTensor.externalSmoothObject ρ

private def externalValueEquiv {d : ℕ} (S : BlockShape d)
    (ρ : Blocks.{uF, uV} T S) (z : Fin S.length → ℂ)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier)}
    (hA : externalObject S (twistedBlocks T S ρ z) = A) :
    letI := T.topology
    BlockTensor T S ρ ≃ₗ[ℂ] A := by
  subst A
  exact LinearEquiv.refl _ _

private theorem externalValueEquiv_symm_of_heq {d : ℕ} (S : BlockShape d)
    (ρ : Blocks.{uF, uV} T S) (z : Fin S.length → ℂ)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier)}
    (hA : externalObject S (twistedBlocks T S ρ z) = A)
    (v : BlockTensor T S ρ) (x : A) (hx : HEq x v) :
    (externalValueEquiv S ρ z hA).symm x = v := by
  subst A
  exact eq_of_heq hx

private def externalInducedEquiv {d : ℕ} (S : BlockShape d)
    (ρ : Blocks.{uF, uV} T S) (z : Fin S.length → ℂ)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier)}
    (hA : externalObject S (twistedBlocks T S ρ z) = A) :
    letI := T.topology
    Representation.Equiv (induced T S ρ z).representation
      (T.normalizedParabolicInduced S A.representation) := by
  subst A
  exact Representation.Equiv.refl _

private theorem externalInducedEquiv_eval {d : ℕ} (S : BlockShape d)
    (ρ : Blocks.{uF, uV} T S) (z : Fin S.length → ℂ)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier)}
    (hA : externalObject S (twistedBlocks T S ρ z) = A) :
    letI := T.topology
    ∀ (f : induced T S ρ z) (g : GeneralLinear d F.Carrier),
      Induction.eval (S.parabolic F.Carrier)
        (twist (T.parabolicHalfModulus S) (A.representation.comp (S.leviProjection F.Carrier)))
        (externalInducedEquiv S ρ z hA f) g =
        externalValueEquiv S ρ z hA (inducedEval (T := T) (B := S) (π := ρ) (s := z) f g) := by
  subst A
  intro f g
  rfl

private def embeddedRankShapeLeviEquiv {d e : ℕ} (Q : BlockShape e) (h : d = e)
    {S : BlockShape d} (hS : S = Q.rankCast h.symm) :
    letI := T.topology
    (Q).leviSubgroup F.Carrier ≃ₜ* S.Levi F.Carrier := by
  subst S
  let := T.topology
  let := isTopologicalRing T
  exact (Q.leviEquivContinuous F.Carrier).symm

private def rankShapeTensorMap {d e : ℕ} (Q : BlockShape e) (h : d = e)
    {S : BlockShape d} (hS : S = Q.rankCast h.symm)
    (ρ : Blocks.{uF, uV} T S) (z : Fin S.length → ℂ)
    {A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (S.Levi F.Carrier)}
    (hA : externalObject S (twistedBlocks T S ρ z) = A) :
    letI := T.topology
    let ρ' : Blocks.{uF, uV} T (Q.rankCast h.symm) := castBlocks hS ρ
    let z' := castParameter hS z
    (embeddedInducing T Q ρ' z').representation.IntertwiningMap
      (A.representation.comp (embeddedRankShapeLeviEquiv (T := T) Q h hS).toMonoidHom) :=
  letI := T.topology
  { toLinearMap := ((blockTensorShapeEquiv hS ρ).symm.trans
      (externalValueEquiv S ρ z hA)).toLinearMap
    isIntertwining' := by
      subst A
      subst S
      intro g
      rfl }

variable {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

local notation "bound" => (Eq.mp (congrArg (· < B.length) hij.symm) j.isLt)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "R" => B.adjacentRefinement i.val bound
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "hRank" => adjacentMergedRank B hij
local notation "hShape" => adjacentRefinement_merged_eq_rankCast B hij

/-- The original inducing factors in one slot of the adjacent refinement. -/
abbrev adjacentComponentBlocks (a : Fin (D).length) : Blocks.{uF, uV} T (R a) :=
  letI := T.topology
  fun b => (B.adjacentBlock_size i.val bound ⟨a, b⟩).symm ▸
    π (B.adjacentBlockEquiv i.val bound ⟨a, b⟩)

/-- The original block parameters in the inner order of a refined slot. -/
abbrev adjacentComponentParameter (a : Fin (D).length) : Fin (R a).length → ℂ :=
  fun b => s (B.adjacentBlockEquiv i.val bound ⟨a, b⟩)

private theorem adjacentComponentTensor_eq (a : Fin (D).length) :
    externalObject (R a)
      (twistedBlocks T (R a) (adjacentComponentBlocks B hij π a)
        (adjacentComponentParameter B hij s a)) =
      adjacentTensorFactors B i.val bound π s a := by
  let := T.topology
  apply congrArg (externalObject (R a))
  funext b
  let e := B.adjacentBlockEquiv i.val bound ⟨a, b⟩
  exact (twist_rankCast (B.adjacentBlock_size i.val bound ⟨a, b⟩).symm (π e) (s e)).symm

/-- The two inducing factors interpreted in the standard two-block shape. -/
abbrev adjacentPairBlocks : Blocks.{uF, uV} T (Q) :=
  let ρ : Blocks.{uF, uV} T ((Q).rankCast (hRank).symm) :=
    castBlocks (hShape).symm (adjacentComponentBlocks B hij π m)
  ρ

/-- The two parameters interpreted in the standard two-block shape. -/
abbrev adjacentPairParameter : Fin 2 → ℂ :=
  castParameter (hShape).symm (adjacentComponentParameter B hij s m)

private theorem adjacentPairLabel (a : Fin 2) :
    B.adjacentBlockEquiv i.val bound
      ⟨m, Fin.cast (B.adjacentRefinement_length_merged i.val bound).symm a⟩ = ![i, j] a := by
  apply Fin.ext
  rw [B.adjacentBlockEquiv_val]
  change i.val + a.val + (if i.val < i.val then 1 else 0) = (![i, j] a).val
  simp only [Nat.lt_irrefl, ite_false, Nat.add_zero]
  fin_cases a
  · exact Nat.add_zero _
  · exact hij

/-- In the standard pair, the first and second parameters are the original
parameters in the two adjacent slots. -/
theorem adjacentPairParameter_apply (a : Fin 2) :
    adjacentPairParameter B hij s a = s (![i, j] a) := by
  rw [adjacentPairParameter, castParameter_apply]
  exact congrArg s (adjacentPairLabel B hij a)

/-- The two inducing factors of the standard pair are the original adjacent
factors, with their ranks interpreted in the standard pair shape. -/
theorem adjacentPairBlocks_apply_heq (a : Fin 2) :
    HEq (adjacentPairBlocks B hij π a) (π (![i, j] a)) := by
  let k := Fin.cast (B.adjacentRefinement_length_merged i.val bound).symm a
  have hr : HEq (adjacentPairBlocks B hij π a) (adjacentComponentBlocks B hij π m k) :=
    castBlocks_apply_heq (hShape).symm (adjacentComponentBlocks B hij π m) a
  refine hr.trans ?_
  change HEq (π (B.adjacentBlockEquiv i.val bound ⟨m, k⟩)) (π (![i, j] a))
  rw [show B.adjacentBlockEquiv i.val bound ⟨m, k⟩ = ![i, j] a from
    adjacentPairLabel B hij a]

/-- The two original entries of a pure tensor in the standard pair model. -/
def adjacentPairTensorEntry (v : ∀ a, π a) : ∀ a, adjacentPairBlocks B hij π a :=
  blockTensorShapeEntries (hShape).symm
    (π := adjacentComponentBlocks B hij π m)
    (fun b => v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))

private theorem adjacentPairTensorEntry_heq (v : ∀ a, π a) (a : Fin 2) :
    HEq (adjacentPairTensorEntry B hij π v a) (v (![i, j] a)) := by
  have h := blockTensorShapeEntries_apply_heq (hShape).symm
    (π := adjacentComponentBlocks B hij π m)
    (fun b => v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩)) a
  change HEq (adjacentPairTensorEntry B hij π v a)
    (v (B.adjacentBlockEquiv i.val bound
      ⟨m, Fin.cast (B.adjacentRefinement_length_merged i.val bound).symm a⟩)) at h
  exact h.trans (by rw [adjacentPairLabel B hij a])

section Swap

local notation "t" => Equiv.swap i j
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "B'" => permutedShape B t
local notation "Q'" =>
  Shahidi.twoBlocks (BlockShape.size B' i) (BlockShape.size B' j)
    (BlockShape.positive B' i) (BlockShape.positive B' j)

private theorem pairLabel_swap (a : Fin 2) :
    (t)⁻¹ (![i, j] a) = ![i, j] ((τ)⁻¹ a) := by
  fin_cases a <;> simp

/-- Reading the standard pair from the swapped inducing family reads the
same parameters in the opposite order. -/
theorem adjacentPairParameter_swap :
    adjacentPairParameter (B') hij (permutedParameter (B := B) t s) =
      permutedParameter (B := Q) τ (adjacentPairParameter B hij s) := by
  funext a
  rw [adjacentPairParameter_apply]
  change s ((t)⁻¹ (![i, j] a)) = adjacentPairParameter B hij s ((τ)⁻¹ a)
  rw [adjacentPairParameter_apply, pairLabel_swap]

/-- The two standard pair models after exchange have equal total rank. -/
theorem adjacentPairSwapRank : (B').size i + (B').size j = B.size i + B.size j := by
  change B.size ((t).symm i) + B.size ((t).symm j) = B.size i + B.size j
  rw [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.add_comm]

/-- Reading the standard shape after the adjacent swap agrees with swapping
the standard pair, through the equality of total ranks. -/
theorem adjacentPairSwapShape :
    (Q') = (permutedShape (Q) τ).rankCast (adjacentPairSwapRank B (i := i) (j := j)).symm := by
  refine BlockShape.ext_of_size rfl ?_
  intro a
  fin_cases a
  · change B.size ((t).symm i) = B.size j
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  · change B.size ((t).symm j) = B.size i
    rw [Equiv.symm_swap, Equiv.swap_apply_right]

/-- The swapped standard pair has the original pair's factors in the
opposite order under the rank and shape transport. -/
theorem adjacentPairBlocks_swap :
    let ρ' : Blocks.{uF, uV} T
        ((permutedShape (Q) τ).rankCast (adjacentPairSwapRank B (i := i) (j := j)).symm) :=
      castBlocks (adjacentPairSwapShape B (i := i) (j := j))
        (adjacentPairBlocks (B') hij (permutedBlocks (T := T) (B := B) t π))
    ρ' = permutedBlocks (T := T) (B := Q) τ (adjacentPairBlocks B hij π) := by
  dsimp only
  funext a
  apply eq_of_heq
  refine (castBlocks_apply_heq (adjacentPairSwapShape B (i := i) (j := j)) _ a).trans ?_
  refine (adjacentPairBlocks_apply_heq (B') hij
    (permutedBlocks (T := T) (B := B) t π) a).trans ?_
  change HEq (π ((t)⁻¹ (![i, j] a))) (adjacentPairBlocks B hij π ((τ)⁻¹ a))
  rw [pairLabel_swap]
  exact (adjacentPairBlocks_apply_heq B hij π ((τ)⁻¹ a)).symm

/-- Identify the coefficient tensor read from the swapped ambient data with
the coefficient tensor of the permuted pair. -/
def adjacentPairSwapValueEquiv :
    BlockTensor T (Q') (adjacentPairBlocks (B') hij (permutedBlocks t π)) ≃ₗ[ℂ]
      BlockTensor T (permutedShape (Q) τ) (permutedBlocks τ (adjacentPairBlocks B hij π)) :=
  blockTensorRankShapeEquiv (permutedShape (Q) τ) (adjacentPairSwapRank B (i := i) (j := j))
    (adjacentPairSwapShape B (i := i) (j := j)) (adjacentPairBlocks_swap B hij π)

/-- Reading a pure tensor after exchanging the ambient blocks gives the
reindexing of its two original pair entries. -/
theorem adjacentPairSwapValueEquiv_tprod (v : ∀ a, π a) :
    adjacentPairSwapValueEquiv B hij π
        (PiTensorProduct.tprod ℂ
          (adjacentPairTensorEntry (B') hij (permutedBlocks t π) (fun a => v ((t)⁻¹ a)))) =
      tensorReindex (adjacentPairBlocks B hij π) τ
        (PiTensorProduct.tprod ℂ (adjacentPairTensorEntry B hij π v)) := by
  let w := adjacentPairTensorEntry B hij π v
  let w' : ∀ a, permutedBlocks (T := T) (B := Q) τ (adjacentPairBlocks B hij π) a :=
    fun a => w ((τ).symm a)
  have he : tensorReindex (adjacentPairBlocks B hij π) τ (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ w' :=
    PiTensorProduct.reindex_tprod (τ) w
  refine Eq.trans ?_ he.symm
  unfold adjacentPairSwapValueEquiv
  apply blockTensorRankShapeEquiv_tprod
  intro a
  refine (adjacentPairTensorEntry_heq B hij π v ((τ)⁻¹ a)).trans ?_
  rw [← pairLabel_swap B (i := i) (j := j) a]
  exact (adjacentPairTensorEntry_heq (B') hij (permutedBlocks t π)
    (fun b => v ((t)⁻¹ b)) a).symm

end Swap

/-- Transport values from the standard pair to the inducing tensor in the
merged Levi factor. -/
abbrev adjacentMergedValueEquiv :=
  ((blockTensorShapeEquiv (hShape).symm (adjacentComponentBlocks B hij π m)).symm).trans
    (externalValueEquiv (R m) (adjacentComponentBlocks B hij π m)
      (adjacentComponentParameter B hij s m) (adjacentComponentTensor_eq B hij π s m))

private theorem adjacentMergedValueEquiv_symm_tprod (v : ∀ a, π a) :
    (adjacentMergedValueEquiv B hij π s).symm
        (PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
          v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))) =
      blockTensorShapeEquiv (hShape).symm (adjacentComponentBlocks B hij π m)
        (PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
          v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))) := by
  let x : BlockTensor T (R m) (adjacentComponentBlocks B hij π m) :=
    PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
      v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))
  let K := blockTensorShapeEquiv (hShape).symm (adjacentComponentBlocks B hij π m)
  let e := externalValueEquiv (R m) (adjacentComponentBlocks B hij π m)
    (adjacentComponentParameter B hij s m) (adjacentComponentTensor_eq B hij π s m)
  change K (e.symm _) = K x
  exact congrArg K (externalValueEquiv_symm_of_heq _ _ _ (adjacentComponentTensor_eq B hij π s m)
    x _ (by rfl))

/-- On pure tensors the inverse merged value transport takes the two
adjacent entries in the standard pair order. -/
theorem adjacentMergedValueEquiv_symm_tprod_apply (v : ∀ a, π a) :
    (adjacentMergedValueEquiv B hij π s).symm
        (PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
          v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))) =
      PiTensorProduct.tprod ℂ (adjacentPairTensorEntry B hij π v) :=
  (adjacentMergedValueEquiv_symm_tprod B hij π s v).trans
    (blockTensorShapeEquiv_tprod (hShape).symm
      (π := adjacentComponentBlocks B hij π m)
      (fun b => v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩)))

/-- On pure tensors the inverse merged value transport is independent of the twist. -/
theorem adjacentMergedValueEquiv_symm_tprod_congr (s' : Fin B.length → ℂ) (v : ∀ a, π a) :
    (adjacentMergedValueEquiv B hij π s).symm
        (PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
          v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))) =
      (adjacentMergedValueEquiv B hij π s').symm
        (PiTensorProduct.tprod ℂ (fun b : Fin (R m).length =>
          v (B.adjacentBlockEquiv i.val bound ⟨m, b⟩))) :=
  (adjacentMergedValueEquiv_symm_tprod B hij π s v).trans
    (adjacentMergedValueEquiv_symm_tprod B hij π s' v).symm

private abbrev adjacentMergedRankEquiv :=
  inducedRankShapeEquiv (Q) hRank (hShape).symm (adjacentComponentBlocks B hij π m)
    (adjacentComponentParameter B hij s m)

/-- Pull back a standard two-block section to the merged factor. -/
abbrev adjacentMergedInducedEquiv :=
  (adjacentMergedRankEquiv B hij π s).trans
    (externalInducedEquiv (R m) (adjacentComponentBlocks B hij π m)
      (adjacentComponentParameter B hij s m) (adjacentComponentTensor_eq B hij π s m))

set_option maxHeartbeats 4200000 in
/-- Pullback of a section to the merged factor evaluates at the
entry-preserving reindexing of its argument. -/
theorem adjacentMergedInducedEquiv_eval :
    letI := T.topology
    ∀ (f : induced T (Q) (adjacentPairBlocks B hij π) (adjacentPairParameter B hij s))
      (g : GeneralLinear ((D).size m) F.Carrier),
      adjacentBlockEval B i.val bound π s m (adjacentMergedInducedEquiv B hij π s f) g =
        adjacentMergedValueEquiv B hij π s
          (inducedEval (T := T) (B := Q) (π := adjacentPairBlocks B hij π)
            (s := adjacentPairParameter B hij s) f (adjacentMergedBlockEquiv B hij g)) := by
  let := T.topology
  intro f g
  have hr := inducedRankShapeEquiv_eval (Q) hRank (hShape).symm
    (adjacentComponentBlocks B hij π m) (adjacentComponentParameter B hij s m) f g
  have he := externalInducedEquiv_eval (R m) (adjacentComponentBlocks B hij π m)
    (adjacentComponentParameter B hij s m) (adjacentComponentTensor_eq B hij π s m)
    (adjacentMergedRankEquiv B hij π s f) g
  exact he.trans (congrArg (externalValueEquiv (R m) (adjacentComponentBlocks B hij π m)
    (adjacentComponentParameter B hij s m) (adjacentComponentTensor_eq B hij π s m)) hr)

set_option maxHeartbeats 4200000 in
/-- The weak integral in the merged slot is the transported signed two-block
integral at the identity, with the original rectangular Haar measure. -/
theorem adjacentMergedPoint_hasIntegral
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI := borel F.Carrier
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let ρ := adjacentPairBlocks B hij π
    let z := adjacentPairParameter B hij s
    ∀ {A : InducedMap T (Q) ρ z (permutedBlocks (T := T) (B := Q) τ ρ)
        (permutedParameter (B := Q) τ z)},
      IsIntertwiningIntegral (T := T) (B := Q) ν.measure τ ρ z A →
      ∀ f : induced T (Q) ρ z,
        SmoothWeakIntegral.HasIntegral (adjacentTensorFactors B i.val bound π s m).representation
          (rectangularMeasure ν (B.size j) (B.size i))
          (fun Y => adjacentBlockEval B i.val bound π s m
            (adjacentMergedInducedEquiv B hij π s f) (adjacentInversionLeviPoint B hij Y m))
          (adjacentMergedValueEquiv B hij π s
            ((tensorReindex (T := T) (B := Q) ρ τ).symm (inducedEval
              (T := T) (B := permutedShape Q τ)
              (π := permutedBlocks (T := T) (B := Q) τ ρ)
              (s := permutedParameter (B := Q) τ z) (A f) 1))) := by
  let := T.topology
  let := isTopologicalRing T
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro τ ρ z A hA f
  let h : (0 : Fin 2).val + 1 = (1 : Fin 2).val := rfl
  have hp := intertwiningIntegral_adjacentRectangle (Q) ν hν h ρ z hA f 1
  let L := rankShapeTensorMap (Q) hRank (hShape).symm
    (adjacentComponentBlocks B hij π m) (adjacentComponentParameter B hij s m)
    (adjacentComponentTensor_eq B hij π s m)
  let η := embeddedRankShapeLeviEquiv (T := T) (Q) hRank (hShape).symm
  have hm := hp.map_of_comp η.toMonoidHom η.continuous L
  have heval (Y : Matrix (Fin (B.size j)) (Fin (B.size i)) F.Carrier) :=
    adjacentMergedInducedEquiv_eval B hij π s f (adjacentInversionLeviPoint B hij Y m)
  simp only [adjacentMergedBlockEquiv_inversionLeviPoint,
    ← adjacentRectangleRadical_twoBlocks (B.positive i) (B.positive j)] at heval
  simp only [mul_one] at hm
  change SmoothWeakIntegral.HasIntegral
    (adjacentTensorFactors B i.val bound π s m).representation
    (rectangularMeasure ν (B.size j) (B.size i))
    (fun Y => adjacentMergedValueEquiv B hij π s
      (inducedEval (T := T) (B := Q) (π := ρ) (s := z) f
        ((weylRepresentative Q τ)⁻¹ * adjacentRectangleRadical Q h Y))) _ at hm
  rw [funext heval]
  exact hm

end Langlands.NormalizedIntertwining

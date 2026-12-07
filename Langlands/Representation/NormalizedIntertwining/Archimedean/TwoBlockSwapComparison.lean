import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentTwoBlock

/-!
# Coordinates for the archimedean two-block interchange

The rectangular open cell and the inversion radical parametrize the same unipotent
matrix. The unsigned block permutation differs from the inverse Tits lift by a
block scalar. Both facts hold over either archimedean field.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

set_option backward.isDefEq.respectTransparency false

private theorem iteratedRightDerivative_mul_left {K : Type} [RCLike K] {N : ℕ}
    (a : Langlands.GeneralLinear N K) (f : Langlands.GeneralLinear N K → ℂ)
    (Xs : List (Matrix (Fin N) (Fin N) K)) :
    iteratedRightDerivative K Xs (fun y => f (a * y)) =
      fun y => iteratedRightDerivative K Xs f (a * y) := by
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
    simp only [iteratedRightDerivative, List.foldr_cons] at ih ⊢
    rw [ih]
    funext y
    let g := iteratedRightDerivative K Xs f
    have harg : (fun h => g (a * (y * h))) = (fun h => g ((a * y) * h)) := by
      funext h
      exact congrArg g (mul_assoc a y h).symm
    exact congrArg (fun u => mfderiv (matrixModel K N) 𝓘(ℝ, ℂ) u 1 X) harg

/-- Left multiplication of the argument by a block scalar preserves the compact-finite
normalized induced space. -/
theorem mul_left_blockScalar_mem_inducedKFinite {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N}
    {π : Blocks K B} {s : Fin B.length → ℂ} {f : Langlands.GeneralLinear N K → ℂ}
    (hf : f ∈ inducedKFinite π s) (a : Fin B.length → Kˣ) :
    (fun y => f (B.blockScalar K a * y)) ∈ inducedKFinite π s := by
  let d := B.blockScalar K a
  refine ⟨⟨hf.1.1.comp contMDiff_mul_left, fun Xs => ?_⟩, ?_⟩
  · rw [iteratedRightDerivative_mul_left]
    let g := iteratedRightDerivative K Xs f
    have hg : g ∈ covariantFunctions π s := hf.1.2 Xs
    refine ⟨fun u hu y => ?_, fun y => ?_⟩
    · change g (d * (u * y)) = g (d * y)
      have heq : d * (u * y) = (d * u * d⁻¹) * (d * y) := by group
      rw [heq, hg.1 _ (B.blockScalar_conj_mem_unipotentSubgroup K a hu)]
    · have hslice : slice B s (fun z => g (d * z)) y = slice B s g (d * y) := by
        funext m
        have hcomm : d * B.leviEmbedding K m = B.leviEmbedding K m * d := by
          change B.leviEmbedding K (B.blockScalarLevi K a) * B.leviEmbedding K m =
            B.leviEmbedding K m * B.leviEmbedding K (B.blockScalarLevi K a)
          simpa only [map_mul] using
            congrArg (B.leviEmbedding K) (B.blockScalarLevi_commute K a m)
        simp only [slice, ← mul_assoc, hcomm]
      rw [hslice]
      exact hg.2 (d * y)
  · let ρ := Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N K)
    let V := Submodule.span ℂ (Set.range fun k : unitaryCompact K N => ρ (k : _) f)
    let L : (Langlands.GeneralLinear N K → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N K → ℂ) :=
      LinearMap.funLeft ℂ ℂ (d * ·)
    have : FiniteDimensional ℂ V := hf.2
    apply (mem_kFiniteVectors_iff ρ (unitaryCompact K N) _).mpr
    refine Submodule.finiteDimensional_of_le (S₂ := V.map L) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    refine ⟨ρ (k : _) f, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    funext y
    exact congrArg f (mul_assoc d y (k : Langlands.GeneralLinear N K))

/-- Translate an induced function on the left by the given block scalar. -/
def translateByBlockScalar {K : Type} [RCLike K] {N : ℕ} {B : BlockShape N}
    {π : Blocks K B} {s : Fin B.length → ℂ} (a : Fin B.length → Kˣ) (f : inducedKFinite π s) :
    inducedKFinite π s :=
  ⟨fun y => (f : Langlands.GeneralLinear N K → ℂ) (B.blockScalar K a * y),
    mul_left_blockScalar_mem_inducedKFinite f.2 a⟩

end Langlands.NormalizedIntertwining.Archimedean

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet

open Langlands.GeneralLinear Langlands.Geometric Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.NormalizedIntertwining (InversionCoordinates adjacentInversionCoordinates
  blockIndex_coordinatePerm coordinatePerm coordinate_lt_iff_of_blockIndex_ne
  mem_reversedPairs_coordinatePerm_iff permutation_twoBlocks_swap_inv permutedShape titsExponent)
open Langlands.NormalizedIntertwining.Archimedean

variable (K : Type) [RCLike K] (r t : ℕ)

set_option allowUnsafeReducibility true in
attribute [local reducible] BlockShape.rankCast BlockShape.permute

local notation "𝓑" => blockShape r t
local notation "N" => r + t + 2
local notation "m" => r + 1
local notation "n" => t + 1

/-- The permutation interchanging the two source blocks. -/
abbrev swapBlocks : Equiv.Perm (Fin 2) := Equiv.swap 0 1

local notation "σ" => swapBlocks

private theorem rankCast_index {d e : ℕ} (C : BlockShape d) (h : d = e)
    (i : Fin C.length) (a : Fin (C.size i)) :
    (C.rankCast h).index i a = (finCongr h) (C.index i a) := by
  subst e
  rfl

private theorem reindex_permutation_blockPermutation {d e : ℕ} (C : BlockShape d)
    (h : d = e) (τ : Equiv.Perm (Fin C.length)) :
    GeneralLinear.reindex (finCongr h) (permutation d K (C.blockPermutation τ)) =
      permutation e K ((C.rankCast h).blockPermutation τ) := by
  subst e
  apply Units.ext
  ext i j
  rfl

private theorem openCellWeyl_eq_unsigned_inv :
    openCellWeyl K r t = (permutation N K (coordinatePerm 𝓑 σ))⁻¹ := by
  let C := Shahidi.twoBlocks m n (Nat.succ_pos _) (Nat.succ_pos _)
  let h : m + n = N := by omega
  change GeneralLinear.reindex (finCongr h) (Shahidi.blockWeyl m n K) = _
  rw [← permutation_twoBlocks_swap_inv (Nat.succ_pos r) (Nat.succ_pos t), map_inv]
  exact congrArg Inv.inv
    (reindex_permutation_blockPermutation K C h (Equiv.swap (0 : Fin 2) 1)⁻¹)

private theorem coordinate_inversion_swap (a b : Fin N) :
    (a < b ∧ coordinatePerm 𝓑 σ b < coordinatePerm 𝓑 σ a) ↔
      blockIndex 𝓑 a = (0 : Fin 2) ∧ blockIndex 𝓑 b = (1 : Fin 2) := by
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [and_congr_right (fun h => (mem_reversedPairs_of_lt h).symm),
    mem_reversedPairs_coordinatePerm_iff]
  change a < b ∧ (blockIndex 𝓑 a, blockIndex 𝓑 b) ∈
    reversedPairs (simpleReflection (0 : Fin 2) 1) ↔ _
  rw [mem_reversedPairs_simpleReflection (show (0 : Fin 2).val + 1 = (1 : Fin 2).val by rfl)]
  constructor
  · rintro ⟨hab, h | ⟨ha, hb⟩⟩
    · exact h
    · have hle := blockIndex_monotone 𝓑 hab.le
      rw [ha, hb] at hle
      exact (not_le_of_gt hlt hle).elim
  · rintro ⟨ha, hb⟩
    have h : blockIndex 𝓑 a < blockIndex 𝓑 b := by rw [ha, hb]; exact hlt
    exact ⟨(coordinate_lt_iff_of_blockIndex_ne 𝓑 h.ne).2 h, Or.inl ⟨ha, hb⟩⟩

private theorem titsExponent_swap (a : Fin N) :
    titsExponent (coordinatePerm 𝓑 σ) a = if blockIndex 𝓑 a = (0 : Fin 2) then n else 0 := by
  classical
  simp only [titsExponent, coordinate_inversion_swap r t]
  by_cases ha : blockIndex 𝓑 a = (0 : Fin 2)
  · simp only [ha, true_and, ite_true]
    have hfilter : Finset.univ.filter (fun b : Fin N => blockIndex 𝓑 b = (1 : Fin 2)) =
        Finset.univ.map ((𝓑).index (1 : Fin 2)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hb
        obtain ⟨j, hj⟩ := exists_index_of_blockIndex_eq 𝓑 hb
        exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        exact blockIndex_index 𝓑 (1 : Fin 2) j
    rw [hfilter, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rfl
  · simp [ha]

/-- The scalar signs of the Tits lift in source order. The first block has sign
`(-1)^(t+1)` and the second block has sign `1`. -/
def swapSigns (i : Fin 2) : Kˣ := (-1) ^ (if i = 0 then n else 0)

/-- The unsigned representative equals the inverse Tits lift multiplied on the left by
the embedded central Levi sign. -/
theorem openCellWeyl_eq_signed :
    openCellWeyl K r t =
      (𝓑).blockScalar K (swapSigns K t) * (weylRepresentative K 𝓑 σ)⁻¹ := by
  have hsign : titsSign K (coordinatePerm 𝓑 σ) = (𝓑).blockScalar K (swapSigns K t) := by
    apply Units.ext
    rw [BlockShape.coe_blockScalar]
    change Matrix.diagonal _ = Matrix.diagonal _
    congr 1
    funext a
    rw [titsExponent_swap]
    simp only [swapSigns, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, blockIndex]
    rfl
  change _ = (𝓑).blockScalar K (swapSigns K t) *
    (permutation N K (coordinatePerm 𝓑 σ) * titsSign K (coordinatePerm 𝓑 σ))⁻¹
  rw [openCellWeyl_eq_unsigned_inv, hsign, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The positions of the inversion radical, written in the exchanged block order. -/
def swapCoordinates : InversionCoordinates 𝓑 σ ≃ Σ _ : Fin n, Fin m :=
  adjacentInversionCoordinates 𝓑 (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by rfl)

variable [MeasurableSpace K]

/-- Read inversion coordinates as a matrix with `t+1` rows and `r+1` columns. -/
def inversionRectangle : (InversionCoordinates 𝓑 σ → K) ≃ᵐ Matrix (Fin n) (Fin m) K :=
  (MeasurableEquiv.piCongrLeft (fun _ => K) (swapCoordinates r t)).trans
    (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin m) => K))

/-- Both coordinate measures are the product of the same field measure on the entries. -/
theorem measurePreserving_inversionRectangle (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure] :
    MeasurePreserving (inversionRectangle K r t) (Measure.pi fun _ => μ.measure)
      (rectangularMeasure μ n m) :=
  (finitePiCurry_preserving (fun (_ : Fin n) (_ : Fin m) => μ.measure)).comp
    (measurePreserving_piCongrLeft (α := fun _ : Σ _ : Fin n, Fin m => K)
      (fun _ => μ.measure) (swapCoordinates r t))

private theorem swapped_index_first (a : Fin n) :
    (permutedShape 𝓑 σ).index (0 : Fin 2) a =
      (finCongr (by omega : n + m = N)) (a.castAdd m) := by
  let h : m + n = N := by omega
  change ((Shahidi.swappedTwoBlocks m n (Nat.succ_pos _) (Nat.succ_pos _)).rankCast h).index
    (0 : Fin 2) a = _
  refine (rankCast_index (Shahidi.swappedTwoBlocks m n (Nat.succ_pos r) (Nat.succ_pos t))
    h (0 : Fin 2) a).trans ?_
  refine (congrArg (finCongr h)
    (Shahidi.swappedTwoBlocks_index (Nat.succ_pos r) (Nat.succ_pos t) (0 : Fin 2) a)).trans ?_
  exact congrArg (fun i => (finCongr h) (Fin.cast (Nat.add_comm n m) i))
    (Shahidi.twoBlocks_index_first (Nat.succ_pos t) (Nat.succ_pos r) a)

private theorem swapped_index_second (a : Fin m) :
    (permutedShape 𝓑 σ).index (1 : Fin 2) a =
      (finCongr (by omega : n + m = N)) (a.natAdd n) := by
  let h : m + n = N := by omega
  change ((Shahidi.swappedTwoBlocks m n (Nat.succ_pos _) (Nat.succ_pos _)).rankCast h).index
    (1 : Fin 2) a = _
  refine (rankCast_index (Shahidi.swappedTwoBlocks m n (Nat.succ_pos r) (Nat.succ_pos t))
    h (1 : Fin 2) a).trans ?_
  refine (congrArg (finCongr h)
    (Shahidi.swappedTwoBlocks_index (Nat.succ_pos r) (Nat.succ_pos t) (1 : Fin 2) a)).trans ?_
  exact congrArg (fun i => (finCongr h) (Fin.cast (Nat.add_comm n m) i))
    (Shahidi.twoBlocks_index_second (Nat.succ_pos t) (Nat.succ_pos r) a)

/-- The rectangular open cell is the same unipotent matrix as the inversion radical. -/
theorem openCellUnipotent_eq_inversionRadical (X : Matrix (Fin n) (Fin m) K) :
    openCellUnipotent K r t X = inversionRadical K 𝓑 σ ((inversionRectangle K r t).symm X) := by
  let C := permutedShape 𝓑 σ
  let e := finCongr (by omega : n + m = N)
  let x := (inversionRectangle K r t).symm X
  let Y : C.RadicalCoordinates K := fun ij a b =>
    if h : σ⁻¹ ij.1.2 < σ⁻¹ ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  have he (a b : Fin (n + m)) : openCellUnipotent K r t X (e a) (e b) =
      Shahidi.upper n m K X a b := by
    change Shahidi.upper n m K X
      (Fin.cast (Nat.add_comm m n) (Fin.cast (by omega : N = m + n) (e a)))
      (Fin.cast (Nat.add_comm m n) (Fin.cast (by omega : N = m + n) (e b))) = _
    rfl
  apply Matrix.GeneralLinearGroup.ext
  intro a b
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  change openCellUnipotent K r t X (e a) (e b) = C.radicalMatrix K Y (e a) (e b)
  rw [he]
  induction a using Fin.addCases <;> induction b using Fin.addCases
  · rename_i a b
    rw [Shahidi.upper_first_first]
    rw [← swapped_index_first r t a, ← swapped_index_first r t b]
    exact (C.radicalMatrix_apply_same K Y (0 : Fin 2) a b).symm
  · rename_i a b
    rw [Shahidi.upper_first_second]
    rw [← swapped_index_first r t a, ← swapped_index_second r t b]
    refine Eq.symm ((C.radicalMatrix_apply_upper K Y (by decide : (0 : Fin 2) < 1) a b).trans ?_)
    change (if h : σ⁻¹ (1 : Fin 2) < σ⁻¹ 0 then _ else 0) = X a b
    rw [dite_eq_left (show σ⁻¹ (1 : Fin 2) < σ⁻¹ 0 by decide)]
    rfl
  · rename_i a b
    rw [Shahidi.upper_second_first]
    rw [← swapped_index_second r t a, ← swapped_index_first r t b]
    exact (C.radicalMatrix_apply_lower K Y (by decide : (0 : Fin 2) < 1) a b).symm
  · rename_i a b
    rw [Shahidi.upper_second_second]
    rw [← swapped_index_second r t a, ← swapped_index_second r t b]
    exact (C.radicalMatrix_apply_same K Y (1 : Fin 2) a b).symm

set_option backward.isDefEq.respectTransparency true in
/-- Changing the unsigned rectangular integral into the standard local intertwining integral
uses the same product field measure and translates the function by the central Levi sign. -/
theorem integral_openCell_eq_intertwiningIntegral (μ : AdditiveHaarMeasure K) [SigmaFinite μ.measure]
    {π : Blocks K 𝓑} {s : Fin (𝓑).length → ℂ}
    {A : InducedMap (B := 𝓑) (B' := permutedShape 𝓑 σ) π s (permutedBlocks (B := 𝓑) σ π)
      (NormalizedIntertwining.permutedParameter (B := 𝓑) σ s)}
    (hA : IsIntertwiningIntegral (F := K) (B := 𝓑) μ σ π s A)
    (f : inducedKFinite π s) (g : Langlands.GeneralLinear N K) :
    ∫ X, (f : Langlands.GeneralLinear N K → ℂ) (openCellWeyl K r t * openCellUnipotent K r t X * g)
        ∂(rectangularMeasure μ n m) =
      (A.val (translateByBlockScalar (swapSigns K t) f) : Langlands.GeneralLinear N K → ℂ) g := by
  let f' := translateByBlockScalar (swapSigns K t) f
  let E := inversionRectangle K r t
  have hE := (measurePreserving_inversionRectangle K r t μ).symm
  let J := fun x : InversionCoordinates 𝓑 σ → K =>
    (f' : Langlands.GeneralLinear N K → ℂ) ((weylRepresentative K 𝓑 σ)⁻¹ *
      inversionRadical K 𝓑 σ x * g)
  have hfun (X : Matrix (Fin n) (Fin m) K) :
      (f : Langlands.GeneralLinear N K → ℂ) (openCellWeyl K r t * openCellUnipotent K r t X * g) =
        J (E.symm X) := by
    rw [openCellWeyl_eq_signed, openCellUnipotent_eq_inversionRadical]
    simp only [J, E, f', translateByBlockScalar, mul_assoc]
  simp only [hfun]
  exact (hE.integral_comp' J).trans (hA f' g).2

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet

import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentPairTransport
import Langlands.Representation.NormalizedIntertwining.CocycleGammaComposition

/-! # The two-block composition determines the ambient adjacent composition -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

private theorem tensorReindex_mul {n : ℕ} {S : BlockShape n} (π : Blocks.{uF, uV} T S)
    (σ τ : Equiv.Perm (Fin S.length)) (x : BlockTensor T S π) :
    tensorReindex (permutedBlocks σ π) τ (tensorReindex π σ x) = tensorReindex π (τ * σ) x :=
  PiTensorProduct.reindex_reindex σ τ x

private theorem compactRestriction_identity_apply {n : ℕ} {S : BlockShape n}
    {π : Blocks.{uF, uV} T S} {σ : Equiv.Perm (Fin S.length)} (hσ : σ = 1)
    {s : Fin S.length → ℂ} (f : induced T S π s) (k : maximalCompact T n) :
    compactRestriction (inducedIdentity π s hσ f) k =
      tensorReindex π σ (compactRestriction f k) := by
  subst σ
  have hr : tensorReindex π 1 = LinearEquiv.refl ℂ (BlockTensor T S π) :=
    PiTensorProduct.reindex_refl
  exact (congrArg (fun E : BlockTensor T S π ≃ₗ[ℂ] BlockTensor T S π =>
    E (compactRestriction f k)) hr).symm

section OppositeComposition

variable {n : ℕ} {S : BlockShape n} {π : Blocks.{uF, uV} T S}
  {σ : Equiv.Perm (Fin S.length)} {hσ : σ * σ = 1}
  {P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
  {P₂ : RationalFamily (permutedBlocks σ π)
    (permutedBlocks (B := permutedShape S σ) σ (permutedBlocks σ π)) id
    (permutedParameter (B := permutedShape S σ) σ)}
  {s : Fin S.length → ℂ} {c : ℂ}

/-- A scalar composition identity can be tested on compact restrictions. -/
theorem oppositeCompositionIsScalar_iff :
    OppositeCompositionIsScalar π σ hσ P₁ P₂ s c ↔
      ∀ (f : induced T S π s) (k : maximalCompact T n),
        c • compactRestriction (P₂.value (permutedParameter σ s) (P₁.value s f)) k =
          tensorReindex (permutedBlocks σ π) σ (tensorReindex π σ (compactRestriction f k)) := by
  let A := (P₂.value (permutedParameter σ s)).comp (P₁.value s)
  let I := inducedIdentity π s hσ
  have hI (f : induced T S π s) (k : maximalCompact T n) :
      compactRestriction (I f) k =
        tensorReindex (permutedBlocks σ π) σ (tensorReindex π σ (compactRestriction f k)) :=
    (compactRestriction_identity_apply hσ f k).trans
      (tensorReindex_mul π σ σ (compactRestriction f k)).symm
  have hA (f : induced T S π s) (k : maximalCompact T n) :
      compactRestriction (c • A f) k =
        c • compactRestriction (P₂.value (permutedParameter σ s) (P₁.value s f)) k :=
    congrFun (map_smul compactRestriction c (A f)) k
  constructor
  · intro h f k
    have hf : c • A f = I f := DFunLike.congr_fun h f
    exact (hA f k).symm.trans ((congrArg (fun x => compactRestriction x k) hf).trans (hI f k))
  · intro h
    change c • A = I
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change c • A f = I f
    apply compactRestriction_injective
    funext k
    exact (hA f k).trans ((h f k).trans (hI f k).symm)

end OppositeComposition

variable {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B)

local notation "t" => Equiv.swap i j
local notation "τ" => Equiv.swap (0 : Fin 2) (1 : Fin 2)
local notation "B'" => permutedShape B t
local notation "π'" => permutedBlocks (T := T) (B := B) t π
local notation "d" => B.size i + B.size j
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "Q₁" => permutedShape (Q) τ
local notation "Q₂" => Shahidi.twoBlocks (BlockShape.size (B') i) (BlockShape.size (B') j)
  (BlockShape.positive (B') i) (BlockShape.positive (B') j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "ρ₁" => permutedBlocks (T := T) (B := Q) τ (ρ)
local notation "ρ₂" => adjacentPairBlocks (B') hij (π')
local notation "hd" => adjacentPairSwapRank B (i := i) (j := j)
local notation "hQ" => adjacentPairSwapShape B (i := i) (j := j)

private theorem adjacentPairCompactPoint_one (g : maximalCompact T N) :
    adjacentPairCompactPoint B hij g 1 = g := by
  apply Subtype.ext
  change adjacentPairEmbedding (F := F) B hij 1 * g.val = g.val
  rw [map_one, one_mul]

private theorem adjacentPairCompactOutputMap_twice
    (α : AdjacentCompactOutsideDual B hij π) (g : maximalCompact T N)
    (x : CompactChart T (permutedShape (B') t) (permutedBlocks (B := B') t (π')))
    (k : maximalCompact T d) :
    let K := adjacentPairSwapValueEquiv B hij π
    let L := adjacentPairCompactValue B hij π α
    let L' := adjacentPairCompactValue (B') hij (π') (adjacentCompactOutsideDualSwap B hij π α)
    let E := tensorReindex π (t)
    let E' := tensorReindex (π') (t)
    let E₂ := tensorReindex (ρ) (τ)
    let E₂' := tensorReindex (ρ₁) (τ)
    let E₃ := tensorReindex (ρ₂) (τ)
    E₂' (K (E₃.symm (adjacentPairCompactOutputMap (B') hij (π') L' g x
      (maximalCompactRankCast (hd).symm k)))) =
      E₂' (E₂ (L (E.symm (E'.symm (x (adjacentPairCompactPoint B hij g k)))))) := by
  intro K L L' E E' E₂ E₂' E₃
  let r : CompactChart T (B') (π') := fun h => E'.symm (x h)
  let h := maximalCompactRankCast (hd).symm k
  let K' := adjacentPairCompactMap (B') hij (π') L' g
  change E₂' (K (E₃.symm (E₃ (K' r h)))) = _
  rw [E₃.symm_apply_apply]
  exact congrArg E₂' (adjacentPairCompactOutputMap_swap B hij π α g r k)

variable
  (M₁ : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
    (permutedParameter (Equiv.swap i j)))
  (M₂ : RationalFamily (permutedBlocks (Equiv.swap i j) π)
    (permutedBlocks (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)
      (permutedBlocks (Equiv.swap i j) π)) id
    (permutedParameter (B := permutedShape B (Equiv.swap i j)) (Equiv.swap i j)))
  (P₁ : RationalFamily (adjacentPairBlocks B hij π)
    (permutedBlocks (Equiv.swap (0 : Fin 2) 1) (adjacentPairBlocks B hij π)) id
    (permutedParameter (Equiv.swap (0 : Fin 2) 1)))
  (P₂ : RationalFamily (permutedBlocks (Equiv.swap (0 : Fin 2) 1) (adjacentPairBlocks B hij π))
    (permutedBlocks (Equiv.swap (0 : Fin 2) (1 : Fin 2))
      (permutedBlocks (Equiv.swap (0 : Fin 2) 1) (adjacentPairBlocks B hij π))) id
    (permutedParameter (Equiv.swap (0 : Fin 2) (1 : Fin 2))))

/-- A scalar identity for the opposite two-block intertwiners transfers to
the opposite ambient adjacent intertwiners on their common regular locus. -/
theorem adjacentScalar_of_pairScalar
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    IsUnnormalizedPresentation ν.measure (t) π M₁ →
    IsUnnormalizedPresentation (B := B') ν.measure (t) (π') M₂ →
    IsUnnormalizedPresentation (B := Q) ν.measure (τ) (ρ) P₁ →
    IsUnnormalizedPresentation (B := Q₁) ν.measure (τ) (ρ₁) P₂ →
    ∀ (s : Fin B.length → ℂ) (c : ℂ),
      let u := permutedParameter (B := B) t s
      let z := adjacentPairParameter B hij s
      let w := permutedParameter (B := Q) τ z
      M₁.IsRegularAt s → M₂.IsRegularAt u → P₁.IsRegularAt z → P₂.IsRegularAt w →
      OppositeCompositionIsScalar (B := Q) (ρ) (τ)
        (Equiv.swap_mul_self (0 : Fin 2) (1 : Fin 2)) P₁ P₂ z c →
      OppositeCompositionIsScalar π (t) (Equiv.swap_mul_self i j) M₁ M₂ s c := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro hM₁ hM₂ hP₁ hP₂
  have hτ : ((hQ) ▸ (τ) : Equiv.Perm (Fin (BlockShape.length ((Q₁).rankCast (hd).symm)))) = τ := by
    apply Equiv.ext
    intro a
    exact castBlockPermutation_apply (hQ) (τ) a
  obtain ⟨P₂', hP₂', htransport⟩ :=
    exists_unnormalizedPresentation_rankShape (T := T) (S := Q₂)
      (hd) (hQ) (adjacentPairBlocks_swap B hij π) hτ ν.measure P₂ hP₂
  intro s c u z w hm₁ hm₂ hp₁ hp₂ hc
  let v := adjacentPairParameter (B') hij u
  have hvw : ((hQ) ▸ v : Fin (BlockShape.length ((Q₁).rankCast (hd).symm)) → ℂ) = w := by
    funext a
    exact (castBlockParameter_apply (hQ) v a).trans
      (congrFun (adjacentPairParameter_swap B hij s) a)
  have hreg := htransport v w hvw
  have hp₂' := hreg.1.mpr hp₂
  let E := tensorReindex π (t)
  let E' := tensorReindex (π') (t)
  let E₂ := tensorReindex (ρ) (τ)
  let E₂' := tensorReindex (ρ₁) (τ)
  let E₃ := tensorReindex (ρ₂) (τ)
  let K := adjacentPairSwapValueEquiv B hij π
  apply oppositeCompositionIsScalar_iff.mpr
  intro f g
  let y := M₁.value s f
  let x := M₂.value u y
  let k : maximalCompact T d := 1
  let x₀ := E.symm (E'.symm (compactRestriction x g))
  let f₀ := compactRestriction f g
  have he : c • x₀ = f₀ := by
    apply sub_eq_zero.mp
    apply adjacentPairSliceValue_separates B hij π 0
    intro α
    let α' := adjacentCompactOutsideDualSwap B hij π α
    let L := adjacentPairCompactValue B hij π α
    let L' := adjacentPairCompactValue (B') hij (π') α'
    let f₂ := adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f
    let y₂ := P₁.value z f₂
    let f₂' := adjacentPairSlice (B') hij (π') u
      (adjacentOutsideDualAt (B') hij (π') u α') g.val y
    have h₁ := compactRestriction_adjacentPairValue B hij π M₁ P₁ ν hν hM₁ hP₁ s hm₁ hp₁ α f g
    have h₂ := compactRestriction_adjacentPairValue (B') hij (π') M₂ P₂' ν hν
      hM₂ hP₂' u hm₂ hp₂' α' y g
    have hs (l : maximalCompact T d) :
        K (compactRestriction f₂' (maximalCompactRankCast (hd).symm l)) =
          compactRestriction y₂ l := by
      have h := compactRestriction_adjacentPairSlice_fixed (B') hij (π') u α' g y
      exact (congrArg K (congrFun h (maximalCompactRankCast (hd).symm l))).trans
        ((adjacentPairCompactOutputMap_swap B hij π α g (compactRestriction y) l).trans (congrFun h₁ l))
    have ht := hreg.2 f₂' y₂ hs k
    let k' := maximalCompactRankCast (hd).symm k
    have ha :
        E₂' (K (E₃.symm
          (adjacentPairCompactOutputMap (B') hij (π') L' g (compactRestriction x) k'))) =
          compactRestriction (P₂.value w y₂) k :=
      (congrArg (fun a => E₂' (K (E₃.symm a))) (congrFun h₂ k')).trans ht
    have ho := adjacentPairCompactOutputMap_twice B hij π α g (compactRestriction x) k
    have hk : adjacentPairCompactPoint B hij g k = g := adjacentPairCompactPoint_one B hij g
    have hx : E₂' (E₂ (L x₀)) = compactRestriction (P₂.value w y₂) k :=
      (congrArg (fun a => E₂' (E₂ (L (E.symm (E'.symm (compactRestriction x a)))))) hk.symm).trans
        (ho.symm.trans ha)
    have hf : compactRestriction f₂ k = L f₀ := by
      have h := congrFun (compactRestriction_adjacentPairSlice_fixed B hij π s α g f) k
      change compactRestriction f₂ k = L (compactRestriction f (adjacentPairCompactPoint B hij g k)) at h
      exact h.trans (congrArg (fun a => L (compactRestriction f a)) hk)
    have hpair :
        c • compactRestriction (P₂.value w y₂) k =
          E₂' (E₂ (compactRestriction f₂ k)) :=
      oppositeCompositionIsScalar_iff.mp hc f₂ k
    have hy : E₂' (E₂ (compactRestriction f₂ k)) = E₂' (E₂ (L f₀)) :=
      congrArg (fun a => E₂' (E₂ a)) hf
    change L (c • x₀ - f₀) = 0
    rw [map_sub, sub_eq_zero, map_smul]
    apply E₂.injective
    apply E₂'.injective
    exact (congrArg E₂' (E₂.map_smul c (L x₀))).trans
      ((E₂'.map_smul c (E₂ (L x₀))).trans ((congrArg (c • ·) hx).trans (hpair.trans hy)))
  have hx : E' (E x₀) = compactRestriction x g :=
    (congrArg E' (E.apply_symm_apply _)).trans (E'.apply_symm_apply _)
  calc
    c • compactRestriction x g = E' (E (c • x₀)) :=
      ((congrArg E' (E.map_smul c x₀)).trans
        ((E'.map_smul c (E x₀)).trans (congrArg (c • ·) hx))).symm
    _ = E' (E f₀) := congrArg (fun a => E' (E a)) he

end Langlands.NormalizedIntertwining

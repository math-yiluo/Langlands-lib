import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentSlice
import Langlands.Representation.NormalizedIntertwining.CompactExtension

/-! # The adjacent slice on the compact picture -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

private theorem pairBound (hij : i.val + 1 = j.val) : i.val + 1 < B.length :=
  Eq.mp (congrArg (· < B.length) hij.symm) j.isLt

local notation "bound" => (pairBound B hij)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "d" => B.size i + B.size j
local notation "E" => adjacentMergedBlockEquiv (F := F) B hij

private theorem adjacentPairLeviPoint_mem_maximalCompact
    (h : maximalCompact T d) (a : Fin (D).length) :
    adjacentPairLeviPoint (F := F) B hij h.val a ∈ maximalCompact T ((D).size a) := by
  by_cases ha : a = m
  · subst a
    have he : adjacentPairLeviPoint (F := F) B hij h.val m = (E).symm h.val :=
      Function.update_self _ _ _
    rw [he, GeneralLinearGroup.mem_integralSubgroup]
    have hh := (GeneralLinearGroup.mem_integralSubgroup (Fin d) T.Integers h.val).1 h.2
    let e := finCongr (adjacentMergedRank B hij)
    refine ⟨fun a b => hh.1 (e a) (e b), ?_⟩
    intro a b
    rw [← map_inv]
    exact hh.2 (e a) (e b)
  · have he : adjacentPairLeviPoint (F := F) B hij h.val a = 1 :=
      Function.update_of_ne ha _ _
    rw [he]
    exact (maximalCompact T ((D).size a)).one_mem

/-- The embedding of the merged factor preserves the maximal compact subgroups. -/
theorem adjacentPairEmbedding_mem_maximalCompact (h : maximalCompact T d) :
    adjacentPairEmbedding (F := F) B hij h.val ∈ maximalCompact T N := by
  have hentries (x : (D).Levi F.Carrier)
      (hx : ∀ a, ∀ b c, x a b c ∈ T.Integers) (b c : Fin N) :
      (D).leviEmbedding F.Carrier x b c ∈ T.Integers := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (D).indexEquiv.surjective b
    obtain ⟨⟨a', c⟩, rfl⟩ := (D).indexEquiv.surjective c
    by_cases ha : a = a'
    · subst a'
      change (D).leviEmbedding F.Carrier x ((D).index a b) ((D).index a c) ∈ T.Integers
      rw [BlockShape.leviEmbedding_apply_same]
      exact hx a b c
    · change (D).leviEmbedding F.Carrier x ((D).index a b) ((D).index a' c) ∈ T.Integers
      rw [BlockShape.leviEmbedding_apply_ne _ _ _ _ _ ha]
      exact T.Integers.zero_mem
  let l := adjacentPairLeviPoint (F := F) B hij h.val
  have hl (a : Fin (D).length) :=
    (GeneralLinearGroup.mem_integralSubgroup (Fin ((D).size a)) T.Integers (l a)).1
      (adjacentPairLeviPoint_mem_maximalCompact B hij h a)
  change (D).leviEmbedding F.Carrier l ∈ maximalCompact T N
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨hentries l (fun a => (hl a).1), ?_⟩
  rw [← map_inv]
  exact hentries l⁻¹ (fun a => (hl a).2)

/-- The outer half-modulus is trivial on the compact part of the pair. -/
theorem adjacentPairHalfModulus_eq_one_of_mem_maximalCompact (h : maximalCompact T d) :
    adjacentPairHalfModulus (T := T) B hij h.val = 1 := by
  let l := adjacentPairLeviPoint (F := F) B hij h.val
  change T.leviHalfModulus D l = 1
  apply (T.leviHalfModulus_eq_one D l).2
  apply MonoidHom.mem_ker.mp
  apply T.normOneLevi_le_ker_leviModulus D
  apply (T.mem_normOneLevi D l).2
  intro a
  exact determinantNorm_eq_one_of_mem_integralSubgroup (T := T) (l a)
    (adjacentPairLeviPoint_mem_maximalCompact B hij h a)

variable (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "z" => adjacentPairParameter B hij s

/-- The point of the ambient compact subgroup used to evaluate a pair slice. -/
def adjacentPairCompactPoint (g : maximalCompact T N) (h : maximalCompact T d) :
    maximalCompact T N :=
  ⟨adjacentPairEmbedding (F := F) B hij h.val, adjacentPairEmbedding_mem_maximalCompact B hij h⟩ * g

/-- Evaluate a compact section along the pair embedding and apply a coefficient map. -/
def adjacentPairCompactMap
    (L : BlockTensor T B π →ₗ[ℂ] BlockTensor T (Q) (ρ)) (g : maximalCompact T N) :
    CompactChart T B π →ₗ[ℂ] CompactChart T (Q) (ρ) where
  toFun f h := L (f (adjacentPairCompactPoint B hij g h))
  map_add' _ _ := funext fun _ => L.map_add _ _
  map_smul' c _ := funext fun _ => L.map_smul c _

/-- Compact restriction of the slice is obtained by the coefficient map on the
ambient compact restriction. -/
theorem compactRestriction_adjacentPairSlice (α : AdjacentOutsideDual B hij π s)
    (g : maximalCompact T N) (f : induced T B π s) :
    compactRestriction (T := T) (B := Q) (π := ρ) (s := z)
        (adjacentPairSlice B hij π s α g.val f) =
      adjacentPairCompactMap B hij π (adjacentPairSliceValue B hij π s α) g
        (compactRestriction (T := T) (B := B) (π := π) (s := s) f) := by
  funext h
  have he := adjacentPairSlice_eval B hij π s α g.val f h.val
  have hm := adjacentPairHalfModulus_eq_one_of_mem_maximalCompact B hij h
  change T.leviHalfModulus D (adjacentPairLeviPoint (F := F) B hij h.val) = 1 at hm
  rw [hm, Units.val_one, inv_one, one_smul] at he
  exact he

/-- The value contraction fixed on the compact chart by an outside functional. -/
def adjacentPairCompactValue (α : AdjacentCompactOutsideDual B hij π) :
    BlockTensor T B π →ₗ[ℂ] BlockTensor T (Q) (ρ) :=
  adjacentPairSliceValue B hij π 0 (adjacentOutsideDualAt B hij π 0 α)

/-- The linear map on compact charts expressing the slice can be fixed across
the whole parameter space. -/
theorem compactRestriction_adjacentPairSlice_fixed (α : AdjacentCompactOutsideDual B hij π)
    (g : maximalCompact T N) (f : induced T B π s) :
    compactRestriction (T := T) (B := Q) (π := ρ) (s := z)
        (adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f) =
      adjacentPairCompactMap B hij π (adjacentPairCompactValue B hij π α) g
        (compactRestriction (T := T) (B := B) (π := π) (s := s) f) := by
  have he := compactRestriction_adjacentPairSlice B hij π s
    (adjacentOutsideDualAt B hij π s α) g f
  have hL := adjacentPairSliceValue_congr B hij π s 0 α
  exact he.trans (congrArg (fun L => adjacentPairCompactMap B hij π L g (compactRestriction f)) hL)

section Integral

local notation "t" => Equiv.swap i j
local notation "B'" => permutedShape B t
local notation "π'" => permutedBlocks (T := T) (B := B) t π
local notation "s'" => permutedParameter (B := B) t s
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "Q'" => permutedShape (Q) τ
local notation "ρ'" => permutedBlocks (T := T) (B := Q) τ (ρ)
local notation "z'" => permutedParameter (B := Q) τ (z)

/-- Evaluate in the target charts, using the value contraction in source
coefficient order and the two tensor reindexings. -/
def adjacentPairCompactOutputMap
    (L : BlockTensor T B π →ₗ[ℂ] BlockTensor T (Q) (ρ)) (g : maximalCompact T N) :
    CompactChart T (B') (π') →ₗ[ℂ] CompactChart T (Q') (ρ') :=
  let R := tensorReindex (T := T) (B := B) π t
  let R₂ := tensorReindex (T := T) (B := Q) (ρ) τ
  LinearMap.pi fun h =>
    R₂.toLinearMap ∘ₗ L ∘ₗ R.symm.toLinearMap ∘ₗ LinearMap.proj (adjacentPairCompactPoint B hij g h)

/-- The integral comparison in the compact charts uses fixed linear maps
on the ambient source and target charts. -/
theorem compactRestriction_adjacentPairIntegral
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    ∀ {A₀ : InducedMap T B π s (π') (s')} {A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z')},
      IsIntertwiningIntegral (T := T) (B := B) ν.measure (t) π s A₀ →
      IsIntertwiningIntegral (T := T) (B := Q) ν.measure (τ) (ρ) (z) A₂ →
      ∀ (α : AdjacentCompactOutsideDual B hij π) (f : induced T B π s) (g : maximalCompact T N),
        adjacentPairCompactOutputMap B hij π (adjacentPairCompactValue B hij π α) g
            (compactRestriction (T := T) (B := B') (π := π') (s := s') (A₀ f)) =
          compactRestriction (T := T) (B := Q') (π := ρ') (s := z')
            (A₂ (adjacentPairSlice B hij π s (adjacentOutsideDualAt B hij π s α) g.val f)) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro A₀ A₂ hA₀ hA₂ α f g
  funext h
  let β := adjacentOutsideDualAt B hij π s α
  let R₂ := tensorReindex (T := T) (B := Q) (ρ) τ
  let x : BlockTensor T B π := (tensorReindex (T := T) (B := B) π t).symm
    (inducedEval (T := T) (B := B') (π := π') (s := s') (A₀ f)
      (adjacentPairEmbedding (F := F) B hij h.val * g.val))
  let y : BlockTensor T (Q') (ρ') := inducedEval (T := T) (B := Q') (π := ρ') (s := z')
    (A₂ (adjacentPairSlice B hij π s β g.val f)) h.val
  have he := adjacentPairSliceValue_integral B hij π s ν hν hA₀ hA₂ β f g.val h.val
  rw [adjacentPairHalfModulus_eq_one_of_mem_maximalCompact B hij h,
    Units.val_one, inv_one, one_smul] at he
  have hv : adjacentPairSliceValue B hij π s β x = R₂.symm y := he
  have hc : adjacentPairSliceValue B hij π s β x = adjacentPairCompactValue B hij π α x :=
    DFunLike.congr_fun (adjacentPairSliceValue_congr B hij π s 0 α) x
  have hr := congrArg (fun a : BlockTensor T (Q) (ρ) => R₂ a) (hc.symm.trans hv)
  exact hr.trans (R₂.apply_symm_apply y)

end Integral

end Langlands.NormalizedIntertwining

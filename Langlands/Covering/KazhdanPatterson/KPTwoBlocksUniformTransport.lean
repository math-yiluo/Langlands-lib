import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.Covering.KazhdanPatterson.RefinedBlockPowerTensor
import Langlands.Group.GL.AdjacentMergeShape

/-! # Reducible two-block products on the shapes `(r, r)` and `uniform 2 r` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

/-- Block shapes of equal ranks with the same number of blocks and the same sizes are
heterogeneously equal. -/
theorem BlockShape.heq_of_size {s t : ℕ} (h : s = t) (B : BlockShape s) (B' : BlockShape t)
    (hl : B.length = B'.length) (hs : ∀ i, B.size i = B'.size (Fin.cast hl i)) : HEq B B' := by
  subst h
  exact heq_of_eq (BlockShape.ext_of_size hl hs)

/-- The shape `(r, r)` of rank `r + r` and the uniform shape with two blocks of size `r` and rank
`2 * r` are heterogeneously equal. -/
theorem heq_twoBlocks_uniformTwo (r : ℕ) (hr : 0 < r) :
    HEq (Shahidi.twoBlocks r r hr hr) (BlockShape.uniform 2 r hr) := by
  refine BlockShape.heq_of_size (by ring) _ _ rfl fun i => ?_
  fin_cases i <;> rfl

/-- The size of block `i` of the shape `(r, r)`. -/
theorem twoBlocks_size_eq (r : ℕ) (hr : 0 < r) (i : Fin (Shahidi.twoBlocks r r hr hr).length) :
    (Shahidi.twoBlocks r r hr hr).size i = r := by
  fin_cases i <;> rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- A reducible normalized induction of a metaplectic tensor product, for some comparison and
central character, on a block shape of rank `s`. -/
def HasReducibleTensorInduction {s : ℕ} (B : BlockShape s) (hB : 0 < B.length)
    (α : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i)) : Prop :=
  ∃ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K s).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
    (ω : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : letI := (D s).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion B
        ((K s).pointwiseMul (determinantTwist H c))) ε),
    IsGenuineMetaplecticTensorProduct B n ((K s).pointwiseMul (determinantTwist H c)) hn (D s) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB α ω τ ∧
    ¬ (letI := (D s).topology;
      ((kpNormalizedInduction ((K s).pointwiseMul (determinantTwist H c)) (D s) hn ε B).obj
        τ).obj.IsIrreducible)

/-- The reducibility predicate transports along heterogeneously equal shapes and families. -/
theorem HasReducibleTensorInduction.of_heq {s t : ℕ} (h : s = t) {B : BlockShape s}
    {B' : BlockShape t} (hB : HEq B B') (hpos : 0 < B.length) (hpos' : 0 < B'.length)
    {α : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i)}
    {α' : ∀ i : Fin B'.length, KPFamilyRep K H c ε D (B'.size i)} (hα : HEq α α')
    (hex : HasReducibleTensorInduction K hn H c ε D hA B hpos α) :
    HasReducibleTensorInduction K hn H c ε D hA B' hpos' α' := by
  subst h
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hα
  exact hex

/-- The family `(ρ₁, ρ₂)` on the shape `(r, r)` and any family on the uniform two-block shape
with the same entries are heterogeneously equal. -/
theorem heq_twoBlocksFamily_uniformTwo {r : ℕ} (hr : 0 < r) (ρ₁ ρ₂ : KPFamilyRep K H c ε D r)
    (α : ∀ i : Fin (BlockShape.uniform 2 r hr).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform 2 r hr).size i))
    (h₀ : α ⟨0, Nat.zero_lt_two⟩ = ρ₁) (h₁ : α ⟨1, Nat.one_lt_two⟩ = ρ₂) :
    HEq (twoBlocksFamily (T := fun s => KPFamilyRep K H c ε D s) hr hr ρ₁ ρ₂) α := by
  apply Function.hfunext rfl
  intro i j hij
  obtain rfl := eq_of_heq hij
  fin_cases i
  · exact heq_of_eq h₀.symm
  · exact heq_of_eq h₁.symm

/-- **From the shape `(r, r)` to the uniform two-block shape.** If some metaplectic tensor
product of `(ρ₁, ρ₂)` on the shape `(r, r)` has reducible normalized induction, so does some
metaplectic tensor product, on the uniform shape with two blocks of size `r`, of any family with
entries `ρ₁, ρ₂`. -/
theorem HasReducibleTensorInduction.uniformTwo_of_twoBlocks {r : ℕ} (hr : 0 < r)
    (ρ₁ ρ₂ : KPFamilyRep K H c ε D r)
    (α : ∀ i : Fin (BlockShape.uniform 2 r hr).length,
      KPFamilyRep K H c ε D ((BlockShape.uniform 2 r hr).size i))
    (h₀ : α ⟨0, Nat.zero_lt_two⟩ = ρ₁) (h₁ : α ⟨1, Nat.one_lt_two⟩ = ρ₂)
    (hex : HasReducibleTensorInduction K hn H c ε D hA (Shahidi.twoBlocks r r hr hr)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep K H c ε D s) hr hr ρ₁ ρ₂)) :
    HasReducibleTensorInduction K hn H c ε D hA (BlockShape.uniform 2 r hr) Nat.zero_lt_two α :=
  HasReducibleTensorInduction.of_heq K hn H c ε D hA (by ring) (heq_twoBlocks_uniformTwo r hr)
    Nat.zero_lt_two Nat.zero_lt_two (heq_twoBlocksFamily_uniformTwo K H c ε D hr ρ₁ ρ₂ α h₀ h₁)
    hex

end Langlands.KazhdanPatterson

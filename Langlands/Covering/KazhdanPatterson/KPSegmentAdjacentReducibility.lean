import Langlands.Covering.KazhdanPatterson.KPAdjacentMergedBlockReducibility
import Langlands.Covering.KazhdanPatterson.KPPairCoinvariantScalar
import Langlands.Covering.KazhdanPatterson.KPPairLeviReducibility
import Langlands.Covering.KazhdanPatterson.KPBlockPairTensorEmbedding
import Langlands.Covering.KazhdanPatterson.KPMergedPairInclusion
import Langlands.Covering.KazhdanPatterson.KPSegmentWordScalarsStandard
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Covering.KazhdanPatterson.BlockScalarCommutator
import Langlands.Representation.Parabolic.OrderedTensorOccurrences

/-!
# Reducibility of the adjacent relative inductions of a segment tensor

Let `Δ = [a, b]_ρ` be a segment whose base `ρ` is an irreducible quasicuspidal genuine
representation of the cover of `GL_r` with reducibility exponent `s₀ = Δ.exponent > 0`, and let
`τ` be a metaplectic tensor product of `(ρ ν_ρ ^ a, …, ρ ν_ρ ^ b)` on the covered Levi of the
uniform shape `(r, …, r)`. For every `k` with `k + 1 < b - a + 1`, the relative induction of `τ`,
read on the covered standard Levi `M̃_I`, to the covered standard Levi `M̃_J` of the merge of
blocks `k` and `k + 1` is not irreducible.

The proof embeds a two-block metaplectic tensor `Y` of `(ρ ν_ρ ^ (a + k), ρ ν_ρ ^ (a + k + 1))` on
the covered Levi of `(r, r)` into `τ` along the inclusion of the merged block. The induction of
`Y` to the cover of `GL_{2r}` is reducible because the exponents differ by `s₀`, and some nonzero
invariant subspace of it has Jacquet module on which a lifted block scalar power acts by a single
scalar. Its image in `M̃_I` acts on `τ` and on the transposed word by the distinct scalars of the
two members, which rules out irreducibility of the induction to `M̃_J`. The covers are assumed
to satisfy the Kazhdan–Patterson torus law, with a skew pairing whose radical is the subgroup of
`n`-th powers, and to admit block comparisons for every block shape.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

variable {t r k : ℕ} (hr : 0 < r) (hk : k + 1 < (BlockShape.uniform t r hr).length)

/-- The merge of blocks `k` and `k + 1` of the uniform shape `(r, …, r)` has a block in position
`k`, of size `r + r`. -/
theorem exists_adjacentMerge_pairSlot (C : BlockShape (t * r))
    (hC : (BlockShape.uniform t r hr).adjacentMerge k hk = C) :
    ∃ j : Fin C.length, j.val = k ∧ r + r = C.size j := by
  subst hC
  exact ⟨BlockShape.adjacentMergeIndex _ k hk, rfl,
    (BlockShape.adjacentMerge_size_merged _ k hk).symm⟩

/-- The merge of blocks `k` and `k + 1` of the uniform shape is refined back to the uniform shape
by the shape `(r, r)` in the merged block and by one-block shapes elsewhere. -/
theorem exists_adjacentMerge_pairRefinement (C : BlockShape (t * r))
    (hC : (BlockShape.uniform t r hr).adjacentMerge k hk = C) (j : Fin C.length) (hj : j.val = k)
    (hs : r + r = C.size j) :
    ∃ S : BlockRefinement C, C.flatten S = BlockShape.uniform t r hr ∧
      (∀ i, i ≠ j → (S i).length = 1) ∧ S j = BlockShape.ofPair r r hr hr hs := by
  subst hC
  refine ⟨(BlockShape.uniform t r hr).adjacentRefinement k hk, ?_, fun i hi => ?_, ?_⟩
  · exact BlockShape.flatten_eq_of_orderedLabels _ _ _
      ((BlockShape.uniform t r hr).adjacentBlockEquiv k hk)
      (fun a b hab => ((BlockShape.uniform t r hr).adjacentBlockEquiv_lt_iff k hk a b).mpr hab)
      ((BlockShape.uniform t r hr).adjacentBlock_size k hk)
  · exact (BlockShape.uniform t r hr).adjacentRefinement_length_of_ne k hk i
      (fun h => hi (Fin.ext (h.trans hj.symm)))
  · have hl : ((BlockShape.uniform t r hr).adjacentRefinement k hk j).length =
        (BlockShape.ofPair r r hr hr hs).length := by
      rw [BlockShape.adjacentRefinement_length, ite_eq_left hj]
      rfl
    refine BlockShape.ext_of_size hl fun l => ?_
    rw [BlockShape.adjacentRefinement_size, ofPair_size_eq hr hs]
    rfl

/-- The blocks of the shape `(r, r)` are the blocks `0` and `1`. -/
theorem ofPair_index_cases {s : ℕ} (hs : r + r = s)
    (i : Fin (BlockShape.ofPair r r hr hr hs).length) :
    i = ⟨0, Nat.zero_lt_two⟩ ∨ i = ⟨1, Nat.one_lt_two⟩ := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl
  | ⟨k + 2, hk⟩ => exact absurd hk (by change ¬ (k + 2 < 2); omega)

end Combinatorics

/-- A power of a lifted scalar matrix lies over a matrix whose determinant is an `e`-th power. -/
theorem coverScalarPower_mem_determinantPowerPreimage {F : Type*} [Field F] {A : Type*}
    [CommGroup A] {r : ℕ} (γ : CentralTwoCocycle (GeneralLinear r F) A) (e : ℕ) (a : Fˣ) :
    coverScalarPower γ e a ∈ determinantPowerPreimage γ e := by
  change projection γ (coverScalarPower γ e a) ∈ determinantPowerSubgroup e r F
  rw [projection_coverScalarPower, mem_determinantPowerSubgroup, determinant_scalar_eq_pow]
  exact ⟨a ^ r, by rw [← pow_mul, ← pow_mul, mul_comm]⟩

section BlockInclusion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear N F) (rootsOfUnity n F))
  {I J : Finset (Fin (N - 1))}
  (S : BlockRefinement (kpRootShape N J)) (hI : kpRootShape N I = (kpRootShape N J).flatten S)
  (κ : ∀ i : Fin (kpRootShape N J).length,
    CentralTwoCocycle (GeneralLinear ((kpRootShape N J).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (kpRootShape N J) κ H c) σ
    (MonoidHom.id _) ((kpRootShape N J).leviEmbedding F))
  (j : Fin (kpRootShape N J).length)
  {I₂ : Finset (Fin ((kpRootShape N J).size j - 1))} (hI₂ : kpRootShape _ I₂ = S j)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include S hI hI₂ in
/-- When the block shape of `I` refines that of `J` by the shape of `I₂` in block `j`, the block
inclusion of the cover of block `j` restricts to a homomorphism from the covered Levi of the shape
of `I₂` to the covered Levi of the shape of `I`. -/
theorem exists_blockLeviInclusion {B : BlockShape N} (hB : kpRootShape N I = B)
    {B₂ : BlockShape ((kpRootShape N J).size j)} (hB₂ : kpRootShape _ I₂ = B₂) :
    ∃ ι : leviPreimage B₂ (twistedBlockCocycle (kpRootShape N J) κ H c j) →* leviPreimage B σ,
      ∀ y, (ι y : σ.Extension) = coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j
        (y : (twistedBlockCocycle (kpRootShape N J) κ H c j).Extension) := by
  subst hB hB₂
  exact ⟨((leviPreimage (kpRootShape N J) σ).subtype.comp
    ((coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j).comp
      (leviPreimage (kpRootShape _ I₂)
        (twistedBlockCocycle (kpRootShape N J) κ H c j)).subtype)).codRestrict
    _ (fun y => mergedBlockInclusion_mem_kpStandardLevi σ S hI κ H c m j hI₂ y.1 y.2),
    fun _ => rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inclusion of a covered standard Levi of the cover of block `j` into `M̃_J`, on underlying
elements of the covers. -/
theorem coe_mergedBlockInclusion_apply (J₂ : Finset (Fin ((kpRootShape N J).size j - 1)))
    (x : kpStandardLevi (twistedBlockCocycle (kpRootShape N J) κ H c j) J₂) :
    ((mergedBlockInclusion σ κ H c m j J₂ x : kpStandardLevi σ J) : σ.Extension) =
      coveredLeviBlockInclusion (kpRootShape N J) σ κ H c m j
        (x : (twistedBlockCocycle (kpRootShape N J) κ H c j).Extension) :=
  rfl

end BlockInclusion

section PairScalars

variable {F : Type*} [Field F] {n : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

variable {t r s k : ℕ} (hr : 0 < r) (hk : k + 1 < (BlockShape.uniform t r hr).length)
  (hs : r + r = s)

/-- A homomorphism from the covered Levi of `(r, r)` that agrees with the inclusions of blocks `k`
and `k + 1` on matrices with `n`-th power determinant carries the lifted block scalar powers of
the two blocks to those of blocks `k` and `k + 1`. -/
theorem pairBlockScalarPower_map
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ι : leviPreimage (BlockShape.ofPair r r hr hr hs) (G s) →*
      leviPreimage (BlockShape.uniform t r hr) (G (t * r)))
    (hι₀ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (0 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k, Nat.lt_of_succ_lt hk⟩ x)
    (hι₁ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (1 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k + 1, hk⟩ x)
    (a : Fˣ) (i : Fin (BlockShape.ofPair r r hr hr hs).length)
    (i' : Fin (BlockShape.uniform t r hr).length) (hi' : i'.val = k + i.val) :
    ι (coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n i a) =
      coveredLeviBlockScalarPower (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m n i' a := by
  obtain ⟨_, hki⟩ := i'
  dsimp only at hi'
  subst hi'
  apply Subtype.ext
  rcases ofPair_index_cases hr hs i with rfl | rfl
  · exact hι₀ (coverScalarPower (G r) n a) (coverScalarPower_mem_determinantPowerPreimage _ n a)
  · exact hι₁ (coverScalarPower (G r) n a) (coverScalarPower_mem_determinantPowerPreimage _ n a)

/-- If a representation of the covered Levi of `(r, r)` embeds along `ι` into a representation
on which each lifted block scalar power of block `i'` acts by `zU i'`, then the lifted block
scalar power of block `i` of `(r, r)` acts on it by `zU (k + i)`. -/
theorem pairBlockScalarPower_action
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform t r hr)
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c) (G (t * r))
      (MonoidHom.id _) ((BlockShape.uniform t r hr).leviEmbedding F))
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id _) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ι : leviPreimage (BlockShape.ofPair r r hr hr hs) (G s) →*
      leviPreimage (BlockShape.uniform t r hr) (G (t * r)))
    (hι₀ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (0 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k, Nat.lt_of_succ_lt hk⟩ x)
    (hι₁ : ∀ x : (G r).Extension, x ∈ determinantPowerPreimage (G r) n →
      ((ι (coveredLeviBlockInclusion (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ (1 : Fin 2) x)) :
          (G (t * r)).Extension) =
        coveredLeviBlockInclusion (BlockShape.uniform t r hr) (G (t * r))
          (fun i => K ((BlockShape.uniform t r hr).size i)) H c m ⟨k + 1, hk⟩ x)
    {VY Vτ : Type*} [AddCommGroup VY] [Module ℂ VY] [AddCommGroup Vτ] [Module ℂ Vτ]
    (ρY : Representation ℂ (leviPreimage (BlockShape.ofPair r r hr hr hs) (G s)) VY)
    (ρτ : Representation ℂ (leviPreimage (BlockShape.uniform t r hr) (G (t * r))) Vτ)
    (h : VY →ₗ[ℂ] Vτ) (hinj : Function.Injective h)
    (hh : ∀ g v, h (ρY g v) = ρτ (ι g) (h v)) (a : Fˣ) (zU : ℕ → ℂ)
    (hτ : ∀ (i' : Fin (BlockShape.uniform t r hr).length) (v : Vτ),
      ρτ (coveredLeviBlockScalarPower (BlockShape.uniform t r hr) (G (t * r))
        (fun i => K ((BlockShape.uniform t r hr).size i)) H c m n i' a) v = zU i'.val • v)
    (i : Fin (BlockShape.ofPair r r hr hr hs).length) (v : VY) :
    ρY (coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n i a) v =
        zU (k + i.val) • v := by
  have hi : i.val < 2 := i.isLt
  have hki : k + i.val < (BlockShape.uniform t r hr).length := by omega
  apply hinj
  rw [hh, map_smul, pairBlockScalarPower_map K H c hr hk hs m m₂ ι hι₀ hι₁ a i ⟨_, hki⟩ rfl, hτ]

end PairScalars

section PairInduction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 4000000 in
/-- Let `Y` be a metaplectic tensor of `ρ ν ^ x` and `ρ ν ^ x'` on the covered Levi of `(r, r)`,
with `x' = x + s₀` for the reducibility exponent `s₀` of the irreducible quasicuspidal `ρ`. If the
lifted block scalar powers of the two blocks act on `Y` by distinct scalars, then the first of
them, read in the whole cover of `GL_{r + r}`, acts by a single scalar on the
`Ũ_{I₂}`-coinvariants of some nonzero invariant subspace of the relative induction of the
pullback of `Y` to `M̃_{I₂}`. -/
theorem exists_pairInduction_coinvariant_scalar {r s : ℕ} (hr : 0 < r) (hs : r + r = s)
    {I₂ : Finset (Fin (s - 1))} (hB₂ : kpRootShape s I₂ = BlockShape.ofPair r r hr hr hs)
    (m₂ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair r r hr hr hs)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.ofPair r r hr hr hs).leviEmbedding F))
    (ω₂ : Subgroup.center (G s).Extension →* ℂˣ)
    (ρ : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hquasi : letI := (D r).topology; IsKPQuasicuspidal (G r) (D r) hn ρ.obj.representation)
    (s₀ : ℝ) (hexpo : IsKPReducibilityExponent hn hA K H c D ε hr ρ s₀) (x x' : ℝ)
    (hx' : x' = x + s₀)
    (Y : letI := (D s).topology
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion (BlockShape.ofPair r r hr hr hs)
        (G s)) ε)
    (hY : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair r r hr hr hs) n (G s) hn (D s) ε
      (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ hA
      (fun i => D ((BlockShape.ofPair r r hr hr hs).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        hr hr hs (kpTwoBlockTwistMember K H c D ε ρ x)
        (kpTwoBlockTwistMember K H c D ε ρ x')) ω₂ Y)
    (a : Fˣ) (zs : Fin (BlockShape.ofPair r r hr hr hs).length → ℂ)
    (hzs : Function.Injective zs)
    (hzY : letI := (D s).topology; ∀ i (v : Y.obj),
      Y.obj.representation (coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n i a) v = zs i • v)
    (z' : kpStandardLevi (G s) Finset.univ)
    (hz' : (z' : (G s).Extension) =
      coveredLeviBlockScalarPower (BlockShape.ofPair r r hr hr hs) (G s)
        (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ n ⟨0, Nat.zero_lt_two⟩ a) :
    letI := (D s).topology
    ∃ V : Subrepresentation ((kpLeviInduction (G s) (D s) hn (Finset.subset_univ I₂)).obj
        (SmoothRep.pullback (kpShapeLeviEquiv (G s) (D s) I₂ hB₂) Y.obj)).representation,
      V ≠ ⊥ ∧ ∃ c' : ℂ, ∀ w : V.toSubmodule,
        V.toRepresentation z' w - c' • w ∈
          Jacquet.Localization.relations V.toRepresentation
            ((kpStandardUnipotent (G s) (D s) hn I₂).subgroupOf
              (kpStandardLevi (G s) Finset.univ)) 1 := by
  let : TopologicalSpace (G s).Extension := (D s).topology
  have hredGL := kpPairLeviInduction_not_isIrreducible hr hn hA K H c D ε ρ s₀ hexpo x x' hx' hs
    m₂ ω₂ Y hY (Finset.subset_univ I₂) rfl hB₂
  have hCus₂ := isKPStandardCuspidal_of_shape (G s) (D s) hn I₂ hB₂ Y.obj
    (kpMetaplecticTensor_quasicuspidal (hτ := hY) (hFactors := fun i => by
      rcases ofPair_index_cases hr hs i with rfl | rfl <;>
        exact IsKPQuasicuspidal.realPowerTwist (G r) (D r) hn _ hquasi _))
  exact kpPairInduction_exists_coinvariant_scalar hr (by omega) (G s) (D s) hn
    (Finset.subset_univ I₂) rfl _ hB₂ rfl (ofPair_size_eq hr hs)
    (fun i => K ((BlockShape.ofPair r r hr hr hs).size i)) H c m₂ Y.obj hY.1 hCus₂ hredGL n hA a
    zs hzs hzY ⟨0, Nat.zero_lt_two⟩ z' hz'

end PairInduction

section PullbackTransport

variable {G₁ H₁ G₂ H₂ : Type*} [Group G₁] [TopologicalSpace G₁] [Group H₁] [TopologicalSpace H₁]
  [Group G₂] [TopologicalSpace G₂] [Group H₂] [TopologicalSpace H₂]

/-- The representation of a pullback along a topological group isomorphism. -/
theorem smoothRepPullback_representation_apply (e : H₁ ≃ₜ* G₁) (A : SmoothRep.{0, _, _} ℂ G₁)
    (g : H₁) (v : A) : (SmoothRep.pullback e A).representation g v = A.representation (e g) v :=
  rfl

/-- A pullback along a topological group isomorphism is irreducible exactly when the
representation is. -/
theorem smoothRepPullback_isIrreducible_iff (e : H₁ ≃ₜ* G₁) (A : SmoothRep.{0, _, _} ℂ G₁) :
    (SmoothRep.pullback e A).IsIrreducible ↔ A.IsIrreducible :=
  CuspidalSupport.isIrreducible_comp_mulEquiv_iff A.representation e.toMulEquiv

/-- A linear map between two smooth representations, read between their pullbacks along
topological group isomorphisms. -/
def pullbackLinearMap (e₁ : H₁ ≃ₜ* G₁) (e₂ : H₂ ≃ₜ* G₂) {A : SmoothRep.{0, _, _} ℂ G₁}
    {B : SmoothRep.{0, _, _} ℂ G₂} (f : A →ₗ[ℂ] B) :
    SmoothRep.pullback e₁ A →ₗ[ℂ] SmoothRep.pullback e₂ B :=
  f

/-- `pullbackLinearMap` is injective when the linear map is. -/
theorem pullbackLinearMap_injective (e₁ : H₁ ≃ₜ* G₁) (e₂ : H₂ ≃ₜ* G₂)
    {A : SmoothRep.{0, _, _} ℂ G₁} {B : SmoothRep.{0, _, _} ℂ G₂} {f : A →ₗ[ℂ] B}
    (hf : Function.Injective f) : Function.Injective (pullbackLinearMap e₁ e₂ f) :=
  hf

/-- A linear map intertwining `A` with `B` along `ι` intertwines the pullbacks of `A` and `B`
along `κ`, when `ι` and `κ` correspond under the two isomorphisms. -/
theorem pullbackLinearMap_intertwining (e₁ : H₁ ≃ₜ* G₁) (e₂ : H₂ ≃ₜ* G₂)
    {A : SmoothRep.{0, _, _} ℂ G₁} {B : SmoothRep.{0, _, _} ℂ G₂} (f : A →ₗ[ℂ] B)
    (ι : G₁ →* G₂) (κ : H₁ →* H₂)
    (hf : ∀ g w, f (A.representation g w) = B.representation (ι g) (f w))
    (hι : ∀ g, ι (e₁ g) = e₂ (κ g)) (g : H₁) (w : SmoothRep.pullback e₁ A) :
    pullbackLinearMap e₁ e₂ f ((SmoothRep.pullback e₁ A).representation g w) =
      (SmoothRep.pullback e₂ B).representation (κ g) (pullbackLinearMap e₁ e₂ f w) := by
  change f (A.representation (e₁ g) w) = B.representation (e₂ (κ g)) (f w)
  exact (hf (e₁ g) w).trans (congrArg (fun x => B.representation x (f w)) (hι g))

end PullbackTransport

section SwappedWord

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- If an element of the uniform covered Levi acts by the scalar `f e` on the word of `X` for
every block permutation `e`, then it acts on the transposed word of `X` at the merge of blocks `k`
and `k + 1` by the scalar of the adjacent transposition. -/
theorem kpAdjacentSwappedWord_apply_eq_smul
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ
      (kpStandardLevi σ (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd))))
    (k : ℕ) (hk : k + 1 < m)
    (z : kpStandardLevi σ (BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.uniform m d hd)))
    (f : Equiv.Perm (Fin m) → ℂ)
    (hfz : letI := D.topology; ∀ e v, (kpUniformWord hd σ D X e).representation z v = f e • v) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ v, (kpAdjacentSwappedWord hd σ D k hk X).representation z v =
      f (SegmentFullJacquet.adjacentSwap k hk) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let c1 : kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D X 1) ≅
      kpAdjacentSwappedWord hd σ D k hk X :=
    (conjugationFunctor (kpUniformPermutationLift hd σ
      ((BlockShape.uniform m d hd).adjacentSwap k hk))
      (kpUniformAdjacentSwap_normalizes hd σ k hk)).mapIso (kpUniformWordOneIso hd σ D X)
  let c2 := SmoothRep.equivOfIso ((kpAdjacentSwappedWordIso hd σ D X k hk 1).symm ≪≫ c1)
  intro v
  have h1 := CentralEigenspaceSplitting.apply_eq_smul_of_equiv c2.symm z _ (hfz _) v
  rw [one_mul] at h1
  exact h1

end SwappedWord


section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "Iₛ" => BlockShape.leviRootSubsetEquiv Δ.degree Δ.shape
local notation "hBₛ" => kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape
local notation "eₛ" => kpShapeLeviEquiv (G Δ.degree) (D Δ.degree) Iₛ hBₛ
set_option quotPrecheck false
set_option hygiene false in
local notation "Xₛ" => (letI := (D Δ.degree).topology; SmoothRep.pullback eₛ τ.obj)

set_option maxHeartbeats 4000000 in
/-- For a segment of positive step with irreducible quasicuspidal base whose step is the
reducibility exponent of the base, the relative induction of a segment tensor, read on the
uniform covered standard Levi, to the covered standard Levi of the merge of blocks `k` and
`k + 1` is not irreducible. The covers satisfy the torus law for a skew pairing whose radical is
the subgroup of `n`-th powers, and admit a block comparison for every block shape. -/
theorem KPSegment.adjacentInduction_not_isIrreducible [NeZero n]
    (hskew : ∀ x y : Fˣ, H y x = (H x y)⁻¹)
    (hrad : ∀ x : Fˣ, (∀ y, H x y = 1) ↔ ∃ z, z ^ n = x)
    (hdiag : ∀ k (t v : Fin k → Fˣ),
      (G k) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F))
    (hstep : 0 < Δ.exponent)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (hexpo : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c) (G Δ.degree)
      (MonoidHom.id (rootsOfUnity n F)) (Δ.shape.leviEmbedding F))
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (τ : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)) ε)
    (hτ : IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      Δ.factors ω τ)
    (k : ℕ) (hk : k + 1 < Δ.length) :
    letI := (D Δ.degree).topology
    ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn
      (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)).obj
        (SmoothRep.pullback eₛ τ.obj)).IsIrreducible := by
  classical
  suffices hmain : ∀ (J : Finset (Fin (Δ.degree - 1)))
      (_ : BlockShape.leviRootSubsetEquiv Δ.degree (Δ.shape.adjacentMerge k hk) = J)
      (hIJ : Iₛ ⊆ J), letI := (D Δ.degree).topology;
      ¬ ((kpLeviInduction (G Δ.degree) (D Δ.degree) hn hIJ).obj Xₛ).IsIrreducible by
    exact hmain _ rfl (kpUniform_roots_subset_adjacentMerge Δ.rank_pos hk)
  intro J hJdef hIJ
  let : TopologicalSpace (G Δ.degree).Extension := (D Δ.degree).topology
  let : IsTopologicalGroup (G Δ.degree).Extension := (D Δ.degree).isTopologicalGroup
  let : TopologicalSpace (G Δ.rank).Extension := (D Δ.rank).topology
  have hr := Δ.rank_pos
  have hn0 : n ≠ 0 := NeZero.ne n
  -- the merged shape, its pair slot and the refinement of the merged block
  have hC : Δ.shape.adjacentMerge k hk = kpRootShape Δ.degree J := by
    subst hJdef
    exact (kpRootShape_leviRootSubsetEquiv Δ.degree _).symm
  obtain ⟨j, hj, hs⟩ :=
    exists_adjacentMerge_pairSlot (t := Δ.length) (r := Δ.rank) Δ.rank_pos hk _ hC
  obtain ⟨S, hflat, hsingle, hSj⟩ := exists_adjacentMerge_pairRefinement (t := Δ.length)
    (r := Δ.rank) Δ.rank_pos hk _ hC j hj hs
  obtain ⟨I₂, hB₂⟩ : ∃ I₂ : Finset (Fin ((kpRootShape Δ.degree J).size j - 1)),
      kpRootShape _ I₂ = BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs :=
    ⟨_, kpRootShape_leviRootSubsetEquiv _ _⟩
  have hI₂ : kpRootShape _ I₂ = S j := hB₂.trans hSj.symm
  have hI : kpRootShape Δ.degree Iₛ = (kpRootShape Δ.degree J).flatten S :=
    (kpRootShape_leviRootSubsetEquiv Δ.degree Δ.shape).trans hflat.symm
  have mp := hmap Δ.degree Δ.degree_pos (kpRootShape Δ.degree J)
  have m₂ := hmap ((kpRootShape Δ.degree J).size j) (by omega)
    (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs)
  let : TopologicalSpace (G ((kpRootShape Δ.degree J).size j)).Extension :=
    (D ((kpRootShape Δ.degree J).size j)).topology
  -- the inclusion of the covered Levi of `(r, r)` along the merged block
  obtain ⟨ι, hιcoe⟩ := exists_blockLeviInclusion (G Δ.degree) S hI
    (fun i => K ((kpRootShape Δ.degree J).size i)) H c mp j hI₂ hBₛ hB₂
  have hι₀ := fun x hx => (hιcoe _).trans
    (coveredLeviBlockInclusion_ofPair_zero (t := Δ.length) (r := Δ.rank) hn hA K H c Δ.rank_pos hk
      _ hC j hj hs mp m₂ m x hx)
  have hι₁ := fun x hx => (hιcoe _).trans
    (coveredLeviBlockInclusion_ofPair_one (t := Δ.length) (r := Δ.rank) hn hA K H c Δ.rank_pos hk
      _ hC j hj hs mp m₂ m x hx)
  -- a two-block tensor of the members `k` and `k + 1` embedded in `τ`
  have hπ : ∀ i : Fin Δ.shape.length, letI := (D (Δ.shape.size i)).topology
      (Δ.factors i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl (G Δ.rank)) (projection (G Δ.rank))
      (D Δ.rank).continuous_projection (projection_inl (G Δ.rank)) ε _ Δ.base).mpr hbase
  have hab : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin Δ.shape.length) ≠ ⟨k + 1, hk⟩ := by
    intro h0
    exact Nat.succ_ne_self k (congrArg Fin.val h0).symm
  obtain ⟨ω₂, Y, hY, h, hinj, hh⟩ := exists_blockPairTensor_embedding (t := Δ.length)
    (r := Δ.rank) hn hA K H c D ε hskew hrad hdiag Δ.rank_pos Δ.length_pos hs m m₂ Δ.factors ω τ hτ
    _ _ hab (hπ _) (hπ _) ι hι₀ hι₁
  -- the scalars of the lifted block scalar powers
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  obtain ⟨α, β, hα, hβ₀, hβ₁, hmember⟩ :=
    Δ.exists_geometric_scalarPower_eigenvalues n hn0 hA a ha hstep hbase
  have hβinj : ∀ p q : ℕ, α * (β : ℂ) ^ p = α * (β : ℂ) ^ q → p = q := by
    intro p q hpq
    have h1 : (β : ℂ) ^ p = (β : ℂ) ^ q := mul_left_cancel₀ hα hpq
    have h2 : β ^ p = β ^ q := by exact_mod_cast h1
    exact pow_right_injective₀ hβ₀ hβ₁.ne h2
  have hτsc : ∀ (i' : Fin Δ.length) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower Δ.shape (G Δ.degree)
        (fun i => K (Δ.shape.size i)) H c m n i' a) v = (α * (β : ℂ) ^ i'.val) • v :=
    fun i' v => hτ.blockScalarPower_action Δ.shape n (G Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
      i' a _ (hmember i'.val) v
  have hzY := pairBlockScalarPower_action (t := Δ.length) (r := Δ.rank) K H c Δ.rank_pos hk hs
    m m₂ ι hι₀ hι₁
    Y.obj.representation τ.obj.representation h hinj hh a (fun p => α * (β : ℂ) ^ p) hτsc
  have hzs : Function.Injective
      (fun i : Fin (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs).length =>
        α * (β : ℂ) ^ (k + i.val)) := fun i i' h0 => Fin.ext (by
    have := hβinj _ _ h0
    omega)
  -- a nonzero invariant subspace with a scalar Jacquet action of the first block scalar
  have hJ₂ : ∀ x, x ∈ kpStandardLevi (G ((kpRootShape Δ.degree J).size j))
      (Finset.univ : Finset (Fin ((kpRootShape Δ.degree J).size j - 1))) := by
    intro x
    rw [kpStandardLevi_univ]
    exact Subgroup.mem_top x
  obtain ⟨z', hz'⟩ : ∃ z' : kpStandardLevi (G ((kpRootShape Δ.degree J).size j)) Finset.univ,
      (z' : (G ((kpRootShape Δ.degree J).size j)).Extension) =
        coveredLeviBlockScalarPower (BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs)
          (G ((kpRootShape Δ.degree J).size j))
          (fun i => K ((BlockShape.ofPair Δ.rank Δ.rank Δ.rank_pos Δ.rank_pos hs).size i)) H c
          m₂ n ⟨0, Nat.zero_lt_two⟩ a :=
    ⟨⟨_, hJ₂ _⟩, rfl⟩
  have hex := exists_pairInduction_coinvariant_scalar hn hA K H c D ε Δ.rank_pos hs
    hB₂ m₂ ω₂ Δ.base hquasi Δ.exponent hexpo (Δ.exponent * ((Δ.start : ℝ) + (k : ℝ)))
    (Δ.exponent * ((Δ.start : ℝ) + ((k + 1 : ℕ) : ℝ))) (by push_cast; ring) Y hY a _ hzs hzY
    z' hz'
  -- the uniform side
  have hXirr := (smoothRepPullback_isIrreducible_iff eₛ τ.obj).mpr hτ.1
  obtain ⟨v₀, hv₀⟩ :=
    @exists_ne _ (Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hXirr) 0
  have hFactors : ∀ i : Fin Δ.shape.length,
      letI := (D (Δ.shape.size i)).topology
      IsKPQuasicuspidal (G (Δ.shape.size i)) (D (Δ.shape.size i)) hn
        (Δ.factors i).obj.representation := fun i =>
    IsKPQuasicuspidal.realPowerTwist (G Δ.rank) (D Δ.rank) hn _ hquasi _
  have hCus := isKPStandardCuspidal_of_shape (G Δ.degree) (D Δ.degree) hn Iₛ hBₛ τ.obj
    (kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := hFactors))
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin Δ.length, i₀.val = k := ⟨⟨k, Nat.lt_of_succ_lt hk⟩, rfl⟩
  obtain ⟨z, hz0⟩ : letI := (D Δ.degree).topology; ∃ z : kpStandardLevi (G Δ.degree) Iₛ,
      (eₛ).symm (coveredLeviBlockScalarPower Δ.shape (G Δ.degree) (fun i => K (Δ.shape.size i))
        H c m n i₀ a) = z :=
    ⟨_, rfl⟩
  have hzB : letI := (D Δ.degree).topology; eₛ z = coveredLeviBlockScalarPower Δ.shape
      (G Δ.degree) (fun i => K (Δ.shape.size i)) H c m n i₀ a := by
    rw [← hz0]
    exact ContinuousMulEquiv.apply_symm_apply _ _
  have hz : ∀ g, z * g = g * z := by
    have hcen := Δ.blockScalarStandard_mem_center hA K H c D ε m a i₀
    rw [hz0] at hcen
    exact fun g => (Subgroup.mem_center_iff.mp hcen g).symm
  have hza : ∀ v, (Xₛ).representation z v = (α * (β : ℂ) ^ k) • v := fun v =>
    (smoothRepPullback_representation_apply eₛ τ.obj z v).trans
      (((congrArg (fun y => τ.obj.representation y v) hzB).trans (hτsc i₀ v)).trans
        (congrArg (fun p : ℕ => (α * (β : ℂ) ^ p) • v) hi₀))
  have h2 : ((SegmentFullJacquet.adjacentSwap (m := Δ.length) k hk) i₀).val = k + 1 := by
    have hi : i₀ = ⟨k, Nat.lt_of_succ_lt hk⟩ := Fin.ext hi₀
    rw [hi, SegmentFullJacquet.adjacentSwap, Equiv.swap_apply_left]
  have hzb := fun v => (kpAdjacentSwappedWord_apply_eq_smul Δ.rank_pos (G Δ.degree) (D Δ.degree)
    Xₛ k hk z (fun e => α * (β : ℂ) ^ (e i₀).val) (fun e w => by
      have h1 := Δ.uniformWord_blockScalarPower_action hn hA K H c D ε m ω τ hτ a α β hmember
        e i₀ w
      rw [hz0] at h1
      exact h1) v).trans (congrArg (fun p : ℕ => (α * (β : ℂ) ^ p) • v) h2)
  have habz : α * (β : ℂ) ^ k ≠ α * (β : ℂ) ^ (k + 1) := fun h0 => by
    have := hβinj _ _ h0
    omega
  -- the embedding of the pulled-back pair tensor along the merged block
  have hY₂ := (smoothRepPullback_isIrreducible_iff (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂)
      Y.obj).mpr hY.1
  have hinj' := pullbackLinearMap_injective (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ hinj
  have hh' := pullbackLinearMap_intertwining (kpShapeLeviEquiv
    (G ((kpRootShape Δ.degree J).size j)) (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ h ι
    (mergedBlockLeviInclusion (G Δ.degree) S hI (fun i => K ((kpRootShape Δ.degree J).size i))
      H c mp j hI₂) hh (fun g => by
        apply Subtype.ext
        rw [hιcoe, kpShapeLeviEquiv_coe, kpShapeLeviEquiv_coe, coe_mergedBlockLeviInclusion])
  have hz₂ : ((mergedBlockInclusion (G Δ.degree) (fun i => K ((kpRootShape Δ.degree J).size i))
      H c mp j Finset.univ z' : kpStandardLevi (G Δ.degree) J) : (G Δ.degree).Extension) = z := by
    rw [coe_mergedBlockInclusion_apply, hz', ← hιcoe,
      pairBlockScalarPower_map (t := Δ.length) (r := Δ.rank) K H c Δ.rank_pos hk hs m m₂ ι hι₀ hι₁
        a ⟨0, Nat.zero_lt_two⟩ i₀ (hi₀.trans (Nat.add_zero k).symm), ← hzB, kpShapeLeviEquiv_coe]
  -- the generic statement is read with the block cover in the form `twistedBlockCocycle`, while
  -- the pair data use the family; both are normalized before they are combined
  have hfin := fun (hh'' : _) (V : _) (hV : _) (c' : ℂ) (hc : _) =>
    kpAdjacentInduction_not_isIrreducible_of_mergedBlock (m := Δ.length) (d := Δ.rank)
      Δ.rank_pos (G Δ.degree) (D Δ.degree) hn hk hJdef.symm hIJ S hI
      (fun i => K ((kpRootShape Δ.degree J).size i)) H c mp
      (fun i => D ((kpRootShape Δ.degree J).size i)) j hI₂ hsingle (Finset.subset_univ I₂) hJ₂
      Xₛ hCus v₀ hv₀ z hz _ _ habz hza hzb
      (SmoothRep.pullback (kpShapeLeviEquiv (G ((kpRootShape Δ.degree J).size j))
        (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) Y.obj) hY₂
      (pullbackLinearMap (kpShapeLeviEquiv (G ((kpRootShape Δ.degree J).size j))
        (D ((kpRootShape Δ.degree J).size j)) I₂ hB₂) eₛ h) hinj' hh'' V hV z' hz₂ c' hc
  beta_reduce at hex hh' hfin ⊢
  delta twistedBlockCocycle KPSegment.degree KPSegment.shape at hex hh' hfin ⊢
  beta_reduce at hex hh' hfin ⊢
  obtain ⟨V, hV, c', hc⟩ := hex
  exact hfin hh' V hV c' hc

end Segment

end Langlands.KazhdanPatterson

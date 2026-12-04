import Langlands.Covering.KazhdanPatterson.RefinedCoverModulus
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Aubert.General.RestrictedLeviTopology
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups

/-!
# The inclusion of one block cover into a covered Levi

For a block shape `B`, a refinement `S` of `B` and a block `j`, the twisted cover of block `j`
maps into the covered Levi of `B` through the comparison with the block cocycle. This module
records how this inclusion meets the covered parabolic subgroup, Levi subgroup and radical of the
flattened refinement: it carries the covered standard parabolic, Levi and radical of the inner
shape `S j` into the corresponding subgroups of the flattened shape, and a block element lies in
the parabolic of the flattened shape exactly when it lies in the inner parabolic. When all other
blocks are not refined, every element of the coarse covered Levi is the product of an element of
the flattened covered Levi and an element of the image. Tuples whose blocks have `e`-th power
determinants and trivial block `j` commute with the image when the coefficients are killed by `e`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open Geometric (BlockRefinement flattenedLeviEquiv flattenedLeviEquiv_embedding
  flattenedLeviProductEquiv)
open BaseChange.TwistedLeviPaleyWiener
  (relParabolic mem_relParabolic relParabolic_eq_refinedParabolic)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (IsSemidirectDecomposition)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id _) (B.leviEmbedding F))
  (j : Fin B.length)

/-- The projection of the image of a block element is the block-diagonal matrix with that
block. -/
theorem projection_coveredLeviBlockInclusion (x : (twistedBlockCocycle B κ H c j).Extension) :
    projection σ (coveredLeviBlockInclusion B σ κ H c m j x).val =
      B.leviEmbedding F (leviBlockInclusion B j (projection (twistedBlockCocycle B κ H c j) x)) :=
  rfl

/-- The block coordinates of the image of a block element. -/
theorem coveredLeviBlockProjection_coveredLeviBlockInclusion
    (x : (twistedBlockCocycle B κ H c j).Extension) :
    coveredLeviBlockProjection B σ (coveredLeviBlockInclusion B σ κ H c m j x) =
      leviBlockInclusion B j (projection (twistedBlockCocycle B κ H c j) x) := by
  apply B.leviEmbedding_injective F
  rw [leviEmbedding_coveredLeviBlockProjection]
  rfl

/-- The inclusion of one block is the lift of the tuple with that single block. -/
theorem coveredLeviBlockInclusion_eq_blockCoverLift
    (x : (twistedBlockCocycle B κ H c j).Extension) :
    coveredLeviBlockInclusion B σ κ H c m j x =
      blockCoverLift B κ H c σ m
        (Pi.mulSingle (M := fun i => (twistedBlockCocycle B κ H c i).Extension) j x) := by
  let t : ∀ i, (twistedBlockCocycle B κ H c i).Extension := Pi.mulSingle j x
  have hr : (fun i => (t i).right) = leviBlockInclusion B j x.right := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp [t, leviBlockInclusion, MonoidHom.mulSingle_apply]
    · simp [t, leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi]
  have hl : (∏ i, (t i).left) = x.left := by
    have ht : (fun i => (t i).left) = Pi.mulSingle j x.left := by
      funext i
      by_cases hi : i = j
      · subst hi
        simp [t]
      · simp [t, Pi.mulSingle_eq_of_ne hi]
    rw [ht, Fintype.prod_pi_mulSingle']
  apply Subtype.ext
  change m.toMonoidHom ⟨x.left, leviBlockInclusion B j x.right⟩ =
    m.toMonoidHom ⟨∏ i, (t i).left, fun i => (t i).right⟩
  rw [hl, hr]

/-- An element of the coarse covered Levi lies in the flattened covered Levi when each of its
blocks lies in the Levi of the corresponding inner shape. -/
theorem mem_refinedLevi_of_blockProjection (x : leviPreimage B σ)
    (hx : ∀ i, coveredLeviBlockProjection B σ x i ∈ (S i).leviSubgroup F) :
    x ∈ (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ) := by
  choose g hg using hx
  let g' := (flattenedLeviProductEquiv F B S).symm g
  refine ⟨g', ?_⟩
  change (B.flatten S).leviEmbedding F g' = projection σ x.val
  rw [← flattenedLeviEquiv_embedding F B S g', ← leviEmbedding_coveredLeviBlockProjection]
  apply congrArg (B.leviEmbedding F)
  change (fun i => (S i).leviEmbedding F (flattenedLeviProductEquiv F B S g' i)) = _
  rw [MulEquiv.apply_symm_apply]
  exact funext hg

/-- The inclusion of a block carries the covered Levi of the inner shape into the flattened
covered Levi. -/
theorem coveredLeviBlockInclusion_mem_refinedLevi (x : (twistedBlockCocycle B κ H c j).Extension)
    (hx : x ∈ leviPreimage (S j) (twistedBlockCocycle B κ H c j)) :
    coveredLeviBlockInclusion B σ κ H c m j x ∈
      (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ) := by
  apply mem_refinedLevi_of_blockProjection
  intro i
  rw [coveredLeviBlockProjection_coveredLeviBlockInclusion]
  by_cases hi : i = j
  · subst hi
    simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    exact hx
  · simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi]
    exact Subgroup.one_mem _

/-- A block element lies in the parabolic of the flattened shape exactly when it lies in the
parabolic of its inner shape. -/
theorem coveredLeviBlockInclusion_mem_parabolic_iff
    (x : (twistedBlockCocycle B κ H c j).Extension) :
    projection σ (coveredLeviBlockInclusion B σ κ H c m j x).val ∈ (B.flatten S).parabolic F ↔
      projection (twistedBlockCocycle B κ H c j) x ∈ (S j).parabolic F := by
  rw [projection_coveredLeviBlockInclusion]
  change leviBlockInclusion B j _ ∈ relParabolic F B (B.flatten S) ↔ _
  rw [relParabolic_eq_refinedParabolic F B S, Geometric.mem_refinedParabolic]
  constructor
  · intro h
    simpa [leviBlockInclusion, MonoidHom.mulSingle_apply] using h j
  · intro h i
    by_cases hi : i = j
    · subst hi
      simpa [leviBlockInclusion, MonoidHom.mulSingle_apply] using h
    · simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi]
      exact Subgroup.one_mem _

/-- If every block other than `j` is not refined, every element of the coarse covered Levi is
an element of the flattened covered Levi times the image of an element of the cover of block
`j`. -/
theorem exists_refinedLevi_mul_coveredLeviBlockInclusion
    (hsingle : ∀ i, i ≠ j → (S i).length = 1) (x : leviPreimage B σ) :
    ∃ y ∈ (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ),
      ∃ g : (twistedBlockCocycle B κ H c j).Extension,
        x = y * coveredLeviBlockInclusion B σ κ H c m j g := by
  let f := coveredLeviComparisonHom B σ κ H c m
  let t := twistedBlockInclusion B κ H c j
  obtain ⟨z, rfl⟩ := coveredLeviComparisonHom_surjective B σ κ H c m x
  let b : (twistedBlockCocycle B κ H c j).Extension := ⟨1, z.right j⟩
  let w := z * (t b)⁻¹
  have hwr : w.right = fun i => if i = j then 1 else z.right i := by
    funext i
    change z.right i * (leviBlockInclusion B j (z.right j))⁻¹ i = _
    by_cases hi : i = j
    · subst hi
      simp [leviBlockInclusion, MonoidHom.mulSingle_apply]
    · simp [leviBlockInclusion, MonoidHom.mulSingle_apply, hi]
  refine ⟨f w, ?_, b, ?_⟩
  · apply mem_refinedLevi_of_blockProjection
    intro i
    have hp : coveredLeviBlockProjection B σ (f w) = w.right := by
      apply B.leviEmbedding_injective F
      rw [leviEmbedding_coveredLeviBlockProjection]
      rfl
    rw [hp, hwr]
    by_cases hi : i = j
    · simp only [hi, ite_true]
      exact Subgroup.one_mem _
    · simp only [hi, ite_false]
      rw [CuspidalSupport.leviSubgroup_eq_top_of_parabolic_eq_top (S i)
        ((S i).singleBlock_parabolic_eq_top (hsingle i hi) F)]
      exact Subgroup.mem_top _
  · change f z = f w * f (t b)
    rw [← map_mul]
    simp [w]

include S in
omit S in
/-- The pairing of a tuple of `e`-th powers with any tuple is trivial in both orders. -/
private theorem torusPairing_eq_one_of_powers' (e : ℕ) (hexp : ∀ a : rootsOfUnity n F, a ^ e = 1)
    (t s : Fin B.length → Fˣ) (ht : ∀ i, ∃ a, a ^ e = t i) :
    torusPairing H c t s = 1 ∧ torusPairing H c s t = 1 := by
  have hl (i : Fin B.length) (b : Fˣ) : H (t i) b = 1 := by
    obtain ⟨a, ha⟩ := ht i
    rw [← ha, map_pow, MonoidHom.pow_apply, hexp]
  have hr (i : Fin B.length) (b : Fˣ) : H b (t i) = 1 := by
    obtain ⟨a, ha⟩ := ht i
    rw [← ha, map_pow, hexp]
  have hlprod : H (∏ i, t i) (∏ i, s i) = 1 := by
    rw [map_prod H, MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one (fun i _ => hl i _)
  have hrprod : H (∏ i, s i) (∏ i, t i) = 1 := by
    rw [map_prod (H (∏ i, s i))]
    exact Finset.prod_eq_one (fun i _ => hr i _)
  constructor
  · rw [torusPairing_apply, hlprod, one_zpow, mul_one]
    exact Finset.prod_eq_one (fun ij _ => hl ij.1 _)
  · rw [torusPairing_apply, hrprod, one_zpow, mul_one]
    exact Finset.prod_eq_one (fun ij _ => hr ij.2 _)

/-- An element of the block model whose block `j` is trivial and whose blocks have `e`-th power
determinants commutes with the inclusion of every element of the cover of block `j`. -/
theorem commute_twistedBlockInclusion_of_power_blocks (e : ℕ)
    (hexp : ∀ a : rootsOfUnity n F, a ^ e = 1)
    (w : (blockLeviCocycle B κ H c).Extension) (hw : w.right j = 1)
    (hpow : ∀ i, ∃ a : Fˣ, a ^ e = determinant (w.right i))
    (g : (twistedBlockCocycle B κ H c j).Extension) :
    Commute w (twistedBlockInclusion B κ H c j g) := by
  let x := leviBlockInclusion B j g.right
  have ht := torusPairing_eq_one_of_powers' B H c e hexp (blockDeterminants B w.right)
    (blockDeterminants B x) hpow
  have hd (i : Fin B.length) : w.right i = 1 ∨ x i = 1 := by
    by_cases hi : i = j
    · exact Or.inl (hi ▸ hw)
    · exact Or.inr (by simp [x, leviBlockInclusion, MonoidHom.mulSingle_apply,
        Pi.mulSingle_eq_of_ne hi])
  have hl : blockLeviCocycle B κ H c (w.right, x) = 1 := by
    rw [blockLeviCocycle_apply, ht.1, mul_one, blockInternalCocycle_apply]
    exact Finset.prod_eq_one (fun i _ => (hd i).elim (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp))
  have hr : blockLeviCocycle B κ H c (x, w.right) = 1 := by
    rw [blockLeviCocycle_apply, ht.2, mul_one, blockInternalCocycle_apply]
    exact Finset.prod_eq_one (fun i _ => (hd i).elim (fun h => by rw [h]; simp)
      (fun h => by rw [h]; simp))
  change w * twistedBlockInclusion B κ H c j g = twistedBlockInclusion B κ H c j g * w
  apply NormalizedTwoCocycle.Extension.ext
  · change w.left * g.left * blockLeviCocycle B κ H c (w.right, x) =
      g.left * w.left * blockLeviCocycle B κ H c (x, w.right)
    simp [hl, hr, mul_comm w.left]
  · change w.right * x = x * w.right
    funext i
    change w.right i * x i = x i * w.right i
    rcases hd i with h | h <;> simp [h]

/-- The lift of a tuple of blocks with `e`-th power determinants and trivial block `j` commutes
with the inclusion of block `j`. -/
theorem commute_blockCoverLift_coveredLeviBlockInclusion (e : ℕ)
    (hexp : ∀ a : rootsOfUnity n F, a ^ e = 1)
    (t : ∀ i, (twistedBlockCocycle B κ H c i).Extension) (htj : t j = 1)
    (ht : ∀ i, t i ∈ powerFactorPreimage B e κ H c i)
    (g : (twistedBlockCocycle B κ H c j).Extension) :
    Commute (blockCoverLift B κ H c σ m t) (coveredLeviBlockInclusion B σ κ H c m j g) := by
  have h := commute_twistedBlockInclusion_of_power_blocks B κ H c j e hexp
    (blockAssembly B κ H c t) (by change (t j).right = 1; rw [htj]; rfl) ht g
  have h' := h.map (coveredLeviComparisonHom B σ κ H c m)
  exact h'

section Radical

variable (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- The inclusion of block `j` carries the lifted radical of the inner shape into the covered
relative radical of the flattened shape. -/
theorem coveredLeviBlockInclusion_mem_refinedCoveredRadical
    (u : (S j).unipotentSubgroup F) :
    coveredLeviBlockInclusion B σ κ H c m j
        ((blockRadicalSection n hn hA (S j) (twistedBlockCocycle B κ H c j)).val u) ∈
      refinedCoveredRadical B S n hn hA σ := by
  rw [← map_coarsePowerProjection_refinedRadical B S n hn hA κ H c σ m (Fin.pos j)]
  let R := fun i => refinedPowerFactorRadicalHom B S n hn hA κ H c i
  let t : ∀ i, powerFactorPreimage B n κ H c i := Pi.mulSingle j (R j u)
  refine ⟨t, ?_, ?_⟩
  · intro i _
    by_cases hi : i = j
    · subst hi
      exact ⟨u, by simp only [t, Pi.mulSingle_eq_same]; rfl⟩
    · change t i ∈ (R i).range
      simp only [t, Pi.mulSingle_eq_of_ne hi]
      exact Subgroup.one_mem _
  · exact coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n hA (Fin.pos j) j (R j u)

end Radical

section Topology

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (Dᵢ : ∀ i, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))

set_option quotPrecheck false

local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "R" => refinedCoveredRadical B S n hn hA σ
local notation "L" => (leviPreimage (B.flatten S) σ).subgroupOf (leviPreimage B σ)
local notation "T" => kpParabolicTriple σ D hn (B.flatten S)
local notation "Tⱼ" => kpParabolicTriple (twistedBlockCocycle B κ H c j) (Dᵢ j) hn (S j)

/-- The inclusion of block `j` carries the covered radical of the inner shape into the covered
relative radical of the flattened shape. -/
theorem coveredLeviBlockInclusion_mem_refinedCoveredRadical_of_mem
    (x : (twistedBlockCocycle B κ H c j).Extension)
    (hx : x ∈ (letI := (Dᵢ j).topology; (Tⱼ).U)) :
    coveredLeviBlockInclusion B σ κ H c m j x ∈ R := by
  obtain ⟨u, rfl⟩ := hx
  exact coveredLeviBlockInclusion_mem_refinedCoveredRadical B S σ κ H c m j hn hA u

/-- The Levi projection of the flattened parabolic, read in the coarse covered Levi, is
compatible with the inclusion of block `j` and the Levi projection of the inner parabolic. -/
theorem refinedCoveredProjection_coveredLeviBlockInclusion
    (q : (twistedBlockCocycle B κ H c j).Extension)
    (hq : q ∈ (letI := (Dᵢ j).topology; (Tⱼ).P))
    (hp : coveredLeviBlockInclusion B σ κ H c m j q ∈
      (letI := D.topology; (T).P.subgroupOf (leviPreimage B σ)))
    (hm : coveredLeviBlockInclusion B σ κ H c m j
      (letI := (Dᵢ j).topology; ((Tⱼ).isSemidirectDecomposition.projection ⟨q, hq⟩ :
        (twistedBlockCocycle B κ H c j).Extension)) ∈ L) :
    letI : TopologicalSpace σ.Extension := D.topology
    (refinedCoveredDecomposition B S σ D hn).projection ⟨_, hp⟩ = ⟨_, hm⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : TopologicalSpace (twistedBlockCocycle B κ H c j).Extension := (Dᵢ j).topology
  rw [IsSemidirectDecomposition.projection_eq_iff]
  change (coveredLeviBlockInclusion B σ κ H c m j
      ((Tⱼ).isSemidirectDecomposition.projection ⟨q, hq⟩ : _))⁻¹ *
    coveredLeviBlockInclusion B σ κ H c m j q ∈ R
  rw [← map_inv, ← map_mul]
  exact coveredLeviBlockInclusion_mem_refinedCoveredRadical_of_mem B S σ κ H c m j hn Dᵢ _
    ((Tⱼ).isSemidirectDecomposition.projection_inv_mul_mem ⟨q, hq⟩)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The positive half modulus is the inverse of the inverse half modulus. -/
private theorem closedHalfCharacter_eq_inv' {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (U M : Subgroup G)
    (hU : IsClosed (U : Set G)) (hMU : M ≤ Subgroup.normalizer (U : Set G)) (x : M) :
    HaarModulus.closedHalfCharacter U hU M hMU x =
      (HaarModulus.closedInverseHalfCharacter U hU M hMU x)⁻¹ := by
  change _ = ((Jacquet.complexCharacter (Jacquet.positiveHalfCharacter
      (HaarModulus.closedRestrictCharacter U hU M hMU)))⁻¹ x)⁻¹
  rw [MonoidHom.inv_apply, inv_inv]
  rfl

set_option maxHeartbeats 850000 in
/-- The positive half modulus of the flattened covered Levi on the coarse relative radical, at
the image of an element of the covered Levi of the inner shape of block `j`, is the half modulus
of the inner covered parabolic. -/
theorem refinedCoveredHalfCharacter_coveredLeviBlockInclusion
    (x : (twistedBlockCocycle B κ H c j).Extension)
    (hx : x ∈ leviPreimage (S j) (twistedBlockCocycle B κ H c j)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).topology
    letI : LocallyCompactSpace (GeneralLinear r F) :=
      LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let hclosed : IsClosed (leviPreimage B σ : Set σ.Extension) :=
      (B.isClosed_leviSubgroup F).preimage D.continuous_projection
    letI : LocallyCompactSpace (leviPreimage B σ) := hclosed.locallyCompactSpace
    letI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    letI : ∀ i, LocallyCompactSpace (twistedBlockCocycle B κ H c i).Extension :=
      fun i => (Dᵢ i).locallyCompactSpace
    HaarModulus.closedHalfCharacter R ((T).closed_U.preimage continuous_subtype_val)
        L (refinedCoveredDecomposition B S σ D hn).levi_le_normalizer
        ⟨coveredLeviBlockInclusion B σ κ H c m j x,
          coveredLeviBlockInclusion_mem_refinedLevi B S σ κ H c m j x hx⟩ =
      HaarModulus.closedHalfCharacter (Tⱼ).U (Tⱼ).closed_U (Tⱼ).M
        (Tⱼ).isSemidirectDecomposition.levi_le_normalizer ⟨x, hx⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ i, TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := fun i => (Dᵢ i).topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hclosed
  let : LocallyCompactSpace (leviPreimage B σ) := hclosed.locallyCompactSpace
  let : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  let : ∀ i, LocallyCompactSpace (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).locallyCompactSpace
  let : ∀ i, IsTopologicalGroup (twistedBlockCocycle B κ H c i).Extension :=
    fun i => (Dᵢ i).isTopologicalGroup
  let y : ∀ i, (twistedBlockCocycle B κ H c i).Extension :=
    Pi.mulSingle (M := fun i => (twistedBlockCocycle B κ H c i).Extension) j x
  have hy (i : Fin B.length) : y i ∈ leviPreimage (S i) (twistedBlockCocycle B κ H c i) := by
    by_cases hi : i = j
    · subst hi
      simpa [y] using hx
    · simp only [y, Pi.mulSingle_eq_of_ne hi]
      exact Subgroup.one_mem _
  have h := refinedCoveredInverseHalfCharacter_blockCoverLift B S σ D hn κ H c m Dᵢ (Fin.pos j)
    y hy
  have hz : (⟨coveredLeviBlockInclusion B σ κ H c m j x,
      coveredLeviBlockInclusion_mem_refinedLevi B S σ κ H c m j x hx⟩ : L) =
      ⟨blockCoverLift B κ H c σ m y, blockCoverLift_mem_refinedLevi B S σ κ H c m y hy⟩ :=
    Subtype.ext (coveredLeviBlockInclusion_eq_blockCoverLift B σ κ H c m j x)
  have hprod : (∏ i, HaarModulus.closedInverseHalfCharacter
      (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)).U
      (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)).closed_U
      (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn (S i)).M
      (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn
        (S i)).isSemidirectDecomposition.levi_le_normalizer ⟨y i, hy i⟩) =
      HaarModulus.closedInverseHalfCharacter (Tⱼ).U (Tⱼ).closed_U (Tⱼ).M
        (Tⱼ).isSemidirectDecomposition.levi_le_normalizer ⟨x, hx⟩ := by
    rw [Finset.prod_eq_single j]
    · congr 1
      exact Subtype.ext (by simp [y])
    · intro i _ hi
      have h1 : (⟨y i, hy i⟩ : (kpParabolicTriple (twistedBlockCocycle B κ H c i) (Dᵢ i) hn
          (S i)).M) = 1 :=
        Subtype.ext (by simp [y, Pi.mulSingle_eq_of_ne hi])
      rw [h1, map_one]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  dsimp only at h
  rw [hz]
  refine (closedHalfCharacter_eq_inv' _ _ _ _ _).trans ?_
  refine (congrArg (·⁻¹) (h.trans hprod)).trans ?_
  exact (closedHalfCharacter_eq_inv' _ _ _ _ _).symm

end Topology

end Langlands.KazhdanPatterson

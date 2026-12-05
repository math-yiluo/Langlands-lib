import Langlands.Covering.KazhdanPatterson.KPFineLeviPowerCount
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentral
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerInduction
import Langlands.Representation.Clifford.RestrictionHomCount
import Langlands.Representation.Tensor.ProductFiltration
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! # Endomorphisms of block tensor products on the power tuples

Let `B` be a block shape of `r` with a refinement `S`. Write `Ĝ` for the product of the block
covers `G_{B_i}`, `Ẑ` for its tuples of central elements, `N̂ = blockCoverPowerSubgroup` for its
power tuples (the tuples whose coordinates lie in the determinant-power preimages), `M` for the
product of the covered refined Levis `M_i ≤ G_{B_i}` and `Q = N̂ ∩ M`.

* `FiniteTensor.rank_piTensorProduct_le_aleph0`: a finite tensor product of spaces of countable
  dimension has countable dimension.
* `Clifford.finiteDimensional_finrank_restriction_end_eq_index`: if `ρ` has one-dimensional
  endomorphisms, `Z` acts through a character, `N` contains every commutator and `ρ` is
  isomorphic to its twists by the characters trivial on `Z ⊔ N`, then the endomorphisms of the
  restriction of `ρ` to `N` form a space of dimension `[G : Z ⊔ N]`.
* `index_sup_blockCoverPowerSubgroup_le`: `[Ĝ : Ẑ ⊔ N̂] ≤ [M : (Ẑ ∩ M) ⊔ Q]`.
* `finiteDimensional_finrank_end_blockPowerExternal_le`: for irreducible representations
  `ρ i` of countable dimension of the block covers with central characters, the endomorphisms of
  the external tensor product of their restrictions to the determinant-power preimages form a
  space of dimension at most `[Ĝ : Ẑ ⊔ N̂]`.
* `refinedCenterCoordinates`: the coordinates `(Ẑ ∩ M) → ∏ᵢ Z(G_{B_i})` of a central tuple.
* `nonempty_equiv_twist_refinedExternal`: under the torus law, with `H` skew-symmetric with
  radical the `n`-th powers, the external tensor product of genuine representations `τS i` of
  the `M_i` is isomorphic to its twists by the characters of `M` trivial on `(Ẑ ∩ M) ⊔ Q`.
* `finiteDimensional_finrank_end_refinedExternal_eq`: if moreover the `τS i` are irreducible
  with central characters, the endomorphisms of the restriction of their external tensor
  product to `Q` form a space of dimension exactly `[M : (Ẑ ∩ M) ⊔ Q]`.
-/

noncomputable section

namespace Langlands.FiniteTensor

/-- A finite tensor product of complex vector spaces of countable dimension has countable
dimension. -/
theorem rank_piTensorProduct_le_aleph0 {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (h : ∀ i, Module.rank ℂ (V i) ≤ Cardinal.aleph0) :
    Module.rank ℂ (PiTensorProduct ℂ V) ≤ Cardinal.aleph0 := by
  have : ∀ i, Countable (Module.Free.ChooseBasisIndex ℂ (V i)) := fun i => by
    rw [← Cardinal.mk_le_aleph0_iff, (Module.Free.chooseBasis ℂ (V i)).mk_eq_rank'']
    exact h i
  rw [← (Basis.piTensorProduct fun i => Module.Free.chooseBasis ℂ (V i)).mk_eq_rank'']
  exact Cardinal.mk_le_aleph0

end Langlands.FiniteTensor

namespace Langlands.Clifford

open Representation

/-- **Endomorphisms of a restriction with one-dimensional endomorphisms.** Let `N` be a normal
subgroup of `G` containing every commutator and `Z` a subgroup acting on `ρ` through a character,
with `Z ⊔ N` normal of finite index. If `ρ` has one-dimensional endomorphisms and is isomorphic to
its twists by all characters trivial on `Z ⊔ N`, the endomorphisms of its restriction to `N` form
a space of dimension `[G : Z ⊔ N]`. -/
theorem finiteDimensional_finrank_restriction_end_eq_index {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (N : Subgroup G) [N.Normal] (ρ : Representation ℂ G V)
    (Z : Subgroup G) [(Z ⊔ N).Normal] [(Z ⊔ N).FiniteIndex]
    (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ N) (ω : Z →* ℂˣ)
    (hω : ∀ (z : Z) (v : V), ρ z v = (ω z : ℂ) • v)
    (htwist : ∀ χ : G →* ℂˣ, Z ⊔ N ≤ χ.ker → Nonempty (ρ.Equiv (Langlands.twist χ ρ)))
    [FiniteDimensional ℂ (ρ.IntertwiningMap ρ)]
    (hone : Module.finrank ℂ (ρ.IntertwiningMap ρ) = 1) :
    FiniteDimensional ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) ∧
      Module.finrank ℂ (IntertwiningMap (ρ.comp N.subtype) (ρ.comp N.subtype)) =
        (Z ⊔ N).index := by
  have hcount := finrank_restriction_intertwiningMap N ρ ρ Z hcomm ω hω hω htwist
  rw [hone, mul_one] at hcount
  refine ⟨Module.finite_of_finrank_pos ?_, hcount⟩
  rw [hcount]
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

end Langlands.Clifford

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "κ" => fun i => K (B.size i)
local notation "η" => fun i j => K ((S i).size j)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "N̂" => blockCoverPowerSubgroup B n κ H c
local notation "Q" => (N̂).subgroupOf M
local notation "Ẑ" => Subgroup.pi Set.univ fun i => Subgroup.center ((G) (B.size i)).Extension

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every commutator of the product of the block covers is a power tuple. -/
theorem commutator_mem_blockCoverPowerSubgroup (x y : ∀ i, ((G) (B.size i)).Extension) :
    x * y * x⁻¹ * y⁻¹ ∈ N̂ := by
  rw [mem_blockCoverPowerSubgroup_iff]
  intro i
  change ∃ a : Fˣ, a ^ n = determinant (projection _ ((x * y * x⁻¹ * y⁻¹) i))
  refine ⟨1, ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel,
    one_pow]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of a covered refined Levi lying in its determinant-power subgroup lies in the
determinant-power preimage of the block cover. -/
theorem val_mem_powerFactorPreimage (i : Fin B.length) (y : leviPreimage (S i) ((G) (B.size i)))
    (hy : y ∈ coveredLeviPowerSubgroup (S i) n ((G) (B.size i))) :
    (y : ((G) (B.size i)).Extension) ∈ powerFactorPreimage B n κ H c i := by
  rw [mem_coveredLeviPowerSubgroup_iff] at hy
  obtain ⟨w, hw⟩ := hy
  choose a ha using fun j => (mem_determinantPowerSubgroup _ _ _).mp (w j).property
  change ∃ b : Fˣ, b ^ n = determinant (projection _ (y : ((G) (B.size i)).Extension))
  refine ⟨∏ j, a j, ?_⟩
  rw [← hw, blockPowerEmbedding, MonoidHom.comp_apply,
    Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => ha j

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every element of a block cover is an element of the covered refined Levi times an element of
the determinant-power preimage. -/
theorem exists_mem_leviPreimage_inv_mul_mem_powerFactorPreimage (i : Fin B.length)
    (g : ((G) (B.size i)).Extension) :
    ∃ m ∈ leviPreimage (S i) ((G) (B.size i)), m⁻¹ * g ∈ powerFactorPreimage B n κ H c i := by
  obtain ⟨m, hm, hdet⟩ := exists_leviPreimage_determinant (σ := (G) (B.size i)) (B := S i)
    (B.positive i) (determinant (projection _ g))
  refine ⟨m, hm, ?_⟩
  change ∃ b : Fˣ, b ^ n = determinant (projection _ (m⁻¹ * g))
  refine ⟨1, ?_⟩
  rw [one_pow, map_mul, map_mul, map_inv, map_inv, hdet, inv_mul_cancel]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The central tuples times the power tuples have index in the product of the block covers at
most the index of the central refined tuples times the refined power tuples in the product of the
covered refined Levis. -/
theorem index_sup_blockCoverPowerSubgroup_le [((Ẑ).subgroupOf M ⊔ Q).FiniteIndex] :
    ((Ẑ) ⊔ N̂).index ≤ ((Ẑ).subgroupOf M ⊔ Q).index := by
  set Kh := (Ẑ) ⊔ N̂ with hKh
  have : Kh.Normal := CommutatorTwistModel.normal_of_commutator_mem _ fun x y =>
    Subgroup.mem_sup_right (commutator_mem_blockCoverPowerSubgroup B K H c x y)
  let f : M →* (∀ i, ((G) (B.size i)).Extension) ⧸ Kh := (QuotientGroup.mk' Kh).comp (M).subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    choose m hm hk using fun i =>
      exists_mem_leviPreimage_inv_mul_mem_powerFactorPreimage B S K H c i (g i)
    refine ⟨⟨m, fun i _ => hm i⟩, ?_⟩
    show ((m : ∀ i, ((G) (B.size i)).Extension) : _ ⧸ Kh) = g
    exact QuotientGroup.eq.mpr
      (Subgroup.mem_sup_right ((mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr hk))
  have hidx : ((⊥ : Subgroup (_ ⧸ Kh)).comap f).index = Kh.index := by
    rw [Subgroup.index_comap_of_surjective _ hf, Subgroup.index_bot, ← Subgroup.index_eq_card]
  have hle : (Ẑ).subgroupOf M ⊔ Q ≤ (⊥ : Subgroup (_ ⧸ Kh)).comap f := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_) <;> rw [Subgroup.mem_comap, Subgroup.mem_bot] <;>
      change ((x : ∀ i, ((G) (B.size i)).Extension) : _ ⧸ Kh) = 1 <;>
      rw [QuotientGroup.eq_one_iff]
    · exact Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mp hx)
    · exact Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp hx)
  rw [← hidx]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
    (Subgroup.index_dvd_of_le hle)

variable (hn : (n : F) ≠ 0)

include hn in
/-- **Endomorphisms of a block tensor product on the power tuples.** Let `ρ i` be irreducible
representations of countable dimension of the block covers on which the centers act through
characters `ωS i`. The endomorphisms of the external tensor product of their restrictions to the
determinant-power preimages form a finite-dimensional space of dimension at most `[Ĝ : Ẑ ⊔ N̂]`,
where `Ĝ` is the product of the block covers, `Ẑ` the tuples of central elements and `N̂` the
power tuples. -/
theorem finiteDimensional_finrank_end_blockPowerExternal_le
    {X : Fin B.length → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
    (ρ : ∀ i, Representation ℂ ((G) (B.size i)).Extension (X i)) [∀ i, (ρ i).IsIrreducible]
    (hrank : ∀ i, Module.rank ℂ (X i) ≤ Cardinal.aleph0)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hω : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : X i),
      ρ i z v = (ωS i z : ℂ) • v) :
    FiniteDimensional ℂ (IntertwiningMap
        (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)
        (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)) ∧
      Module.finrank ℂ (IntertwiningMap
        (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)
        (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)) ≤
        ((Ẑ) ⊔ N̂).index := by
  have hS : ∀ i (φ : (ρ i).IntertwiningMap (ρ i)), ∃ a : ℂ, φ = a • IntertwiningMap.id (ρ i) :=
    fun i φ => (countableDimensionalSchur (ρ i) (hrank i) inferInstance φ).exists
  have hirr : (FiniteTensor.external ρ).IsIrreducible := FiniteTensor.isIrreducible_external ρ hS
  have hschur := Clifford.finiteDimensional_finrank_end_le_one (FiniteTensor.external ρ) fun φ =>
    (countableDimensionalSchur _ (FiniteTensor.rank_piTensorProduct_le_aleph0 hrank) hirr φ).exists
  have := hschur.1
  have : (N̂).FiniteIndex := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  have : ((Ẑ) ⊔ N̂).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have hcomm := commutator_mem_blockCoverPowerSubgroup B K H c
  have : ((Ẑ) ⊔ N̂).Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hcomm x y)
  let ωh : (Ẑ) →* ℂˣ :=
    (BaseChange.piProductCharacter ωS).comp (FiniteTensor.productSubgroupCoordinates _)
  obtain ⟨hfd, hle⟩ := Clifford.finiteDimensional_finrank_restriction_end_le (N̂)
    (FiniteTensor.external ρ) (Ẑ) hschur.2 hcomm ωh fun z v => by
      rw [external_apply_eq_prod_smul ρ (z : ∀ i, ((G) (B.size i)).Extension)
        (fun i => (ωS i ⟨(z : ∀ i, ((G) (B.size i)).Extension) i, z.property i (Set.mem_univ i)⟩ :
          ℂ))
        (fun i w => hω i ⟨(z : ∀ i, ((G) (B.size i)).Extension) i, z.property i (Set.mem_univ i)⟩ w) v]
      simp [ωh, BaseChange.piProductCharacter_apply, FiniteTensor.productSubgroupCoordinates]
  let φ : (N̂) →* ∀ i, powerFactorPreimage B n κ H c i :=
    { toFun := fun x i => ⟨(x : ∀ i, ((G) (B.size i)).Extension) i,
        (mem_blockCoverPowerSubgroup_iff B n κ H c _).mp x.property i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨⟨fun i => (y i).val, (mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr fun i => (y i).property⟩,
      rfl⟩
  let e := Clifford.compIntertwiningMapEquivOfSurjective φ hφ
    (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)
    (FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype)
  have : FiniteDimensional ℂ (IntertwiningMap
      ((FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype).comp φ)
      ((FiniteTensor.external fun i => (ρ i).comp (powerFactorPreimage B n κ H c i).subtype).comp
        φ)) := hfd
  exact ⟨LinearEquiv.finiteDimensional e, e.finrank_eq.symm.trans_le hle⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The tuple of central elements of the block covers given by a central tuple of the product of
the covered refined Levis. -/
def refinedCenterCoordinates :
    (Ẑ).subgroupOf M →* ∀ i, Subgroup.center ((G) (B.size i)).Extension where
  toFun z i := ⟨((z : M) : ∀ i, ((G) (B.size i)).Extension) i,
    (Subgroup.mem_subgroupOf.mp z.property) i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))

local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

include hn mᵢ in
set_option maxHeartbeats 1600000 in
/-- **Twist invariance of the refined external tensor product.** Under the torus law, with `H`
skew-symmetric with radical the `n`-th powers, the external tensor product of genuine
representations of the covered refined Levis is isomorphic to its twist by every character of
the product of the covered refined Levis trivial on the central tuples and the power tuples. -/
theorem nonempty_equiv_twist_refinedExternal
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (χ : M →* ℂˣ) (hχ : (Ẑ).subgroupOf M ⊔ Q ≤ χ.ker) :
    Nonempty (Representation.Equiv (ρS) (Langlands.twist χ (ρS))) := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let p : ∀ i, M →* leviPreimage (S i) ((G) (B.size i)) := fun i =>
    (Pi.evalMonoidHom (fun i => ↥(leviPreimage (S i) ((G) (B.size i)))) i).comp
      (FiniteTensor.productSubgroupCoordinates Mᵢ)
  let N' : Subgroup M := ⨅ i, (coveredLeviPowerSubgroup (S i) n ((G) (B.size i))).comap (p i)
  have hcomm' : ∀ x y : M, x * y * x⁻¹ * y⁻¹ ∈ N' := fun x y => Subgroup.mem_iInf.mpr fun i => by
    rw [Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv, ← commutatorElement_def]
    exact commutatorElement_mem_coveredLeviPowerSubgroup (S i) n ((G) (B.size i)) (p i x) (p i y)
  have : ∀ i, (coveredLeviPowerSubgroup (S i) n ((G) (B.size i))).FiniteIndex := fun i =>
    coveredLeviPowerSubgroup_finiteIndex (S i) n ((G) (B.size i)) hn
  have : N'.FiniteIndex := Subgroup.finiteIndex_iInf fun i => inferInstance
  have : ((Ẑ).subgroupOf M ⊔ N').FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have : ((Ẑ).subgroupOf M ⊔ N').Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hcomm' x y)
  have hτ : ∀ i (j : Fin (S i).length) (t u : Fin ((S i).size j) → Fˣ),
      twistedBlockCocycle (S i) ((η) i) H c j (diagonalUnits t, diagonalUnits u) =
        torusPairing H c t u :=
    fun i j => hG ((S i).size j)
  let ψ : (∀ i, Fin (S i).length → Fˣ) →* M →* ℂˣ :=
    { toFun := fun μ => (BaseChange.piProductCharacter fun i =>
          blockScalarTwist (S i) c ((η) i) H ((G) (B.size i)) ε.val (μ i)).comp
        (FiniteTensor.productSubgroupCoordinates Mᵢ)
      map_one' := by ext x; simp [BaseChange.piProductCharacter_apply]
      map_mul' := fun μ ν => by
        ext x; simp [BaseChange.piProductCharacter_apply, Finset.prod_mul_distrib] }
  have hψ : ∀ μ x, ψ μ x =
      ∏ i, blockScalarTwist (S i) c ((η) i) H ((G) (B.size i)) ε.val (μ i) (p i x) :=
    fun μ x => BaseChange.piProductCharacter_apply _ _
  have hψK : ∀ μ, (Ẑ).subgroupOf M ⊔ N' ≤ (ψ μ).ker := fun μ => sup_le
    (fun z hz => by
      rw [MonoidHom.mem_ker, hψ]
      exact Finset.prod_eq_one fun i _ => blockScalarTwist_eq_one_of_mem_center (S i) c ((η) i) H
        ((G) (B.size i)) (mᵢ i) ε.val (μ i) (p i z)
        ((Subgroup.mem_subgroupOf.mp hz) i (Set.mem_univ i)))
    (fun q hq => by
      rw [MonoidHom.mem_ker, hψ]
      exact Finset.prod_eq_one fun i _ => blockScalarTwist_eq_one_of_mem_power (S i) c ((η) i) H
        ((G) (B.size i)) ε.val (hτ i) hskew n hn hA (μ i) (p i q) (Subgroup.mem_iInf.mp hq i))
  have hsep : ∀ x : M, (∀ μ, ψ μ x = 1) → x ∈ (Ẑ).subgroupOf M ⊔ N' := by
    intro x hx
    have hmem : ∀ i, p i x ∈ coveredLeviAmbientCenter (S i) ((G) (B.size i)) ⊔
        coveredLeviPowerSubgroup (S i) n ((G) (B.size i)) := fun i =>
      mem_sup_of_blockScalarTwist_eq_one (S i) c ((η) i) H ((G) (B.size i)) ε.val (hτ i) hskew n hn
        hA (B.positive i) (hG (B.size i)) hrad ε.property (p i x) fun ν => by
          have h := hx (Pi.mulSingle i ν)
          rw [hψ, Finset.prod_eq_single i (fun j _ hj => by
              rw [Pi.mulSingle_eq_of_ne hj, map_one, MonoidHom.one_apply])
            (fun h => absurd (Finset.mem_univ i) h), Pi.mulSingle_eq_same] at h
          exact h
    choose z hz q hq hzq using fun i => Subgroup.mem_sup_of_normal_right.mp (hmem i)
    let z' : M := ⟨fun i => (z i : ((G) (B.size i)).Extension), fun i _ => (z i).property⟩
    let q' : M := ⟨fun i => (q i : ((G) (B.size i)).Extension), fun i _ => (q i).property⟩
    have hz' : z' ∈ (Ẑ).subgroupOf M := Subgroup.mem_subgroupOf.mpr fun i _ => hz i
    have hq' : q' ∈ N' := Subgroup.mem_iInf.mpr fun i => hq i
    have hx' : x = z' * q' := Subtype.ext (funext fun i => (congrArg Subtype.val (hzq i)).symm)
    rw [hx']
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz') (Subgroup.mem_sup_right hq')
  have htw : ∀ μ, Nonempty (Representation.Equiv (ρS) (Langlands.twist (ψ μ) (ρS))) := fun μ => by
    have e : ∀ i, ((τS i).obj.representation).Equiv (Langlands.twist
        (blockScalarTwist (S i) c ((η) i) H ((G) (B.size i)) ε.val (μ i))
        (τS i).obj.representation) := fun i =>
      Classical.choice (nonempty_equiv_twist_blockScalarTwist (S i) c ((η) i) H ((G) (B.size i))
        (mᵢ i) ε.val (τS i).obj.representation (fun a v => (τS i).property a v) (μ i))
    let E := FiniteTensorFiltration.externalCongr e
    refine ⟨Representation.Equiv.mk E.toLinearEquiv fun x => ?_⟩
    have h := DFunLike.congr_fun (BaseChange.twist_external_piProductCharacter
      (fun i => blockScalarTwist (S i) c ((η) i) H ((G) (B.size i)) ε.val (μ i))
      (fun i => (τS i).obj.representation)) (FiniteTensor.productSubgroupCoordinates Mᵢ x)
    have h2 := E.isIntertwining' (FiniteTensor.productSubgroupCoordinates Mᵢ x)
    rw [← h] at h2
    exact h2
  have hN'Q : N' ≤ Q := fun x hx => Subgroup.mem_subgroupOf.mpr
    ((mem_blockCoverPowerSubgroup_iff B n κ H c _).mpr fun i =>
      val_mem_powerFactorPreimage B S K H c i (p i x) (Subgroup.mem_iInf.mp hx i))
  exact Clifford.nonempty_equiv_twist_of_separating (N := N') (σ := ρS) (Z := (Ẑ).subgroupOf M)
    hcomm' ψ hψK hsep htw χ ((sup_le_sup_left hN'Q _).trans hχ)

include hn in
set_option maxHeartbeats 1600000 in
/-- **Schur's lemma for the refined external tensor product.** If the representations `τS i` are
irreducible, the endomorphisms of their external tensor product, as a representation of the
product of the covered refined Levis, form a space of dimension one. -/
theorem finiteDimensional_finrank_end_refinedExternal_eq_one
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible) :
    FiniteDimensional ℂ (IntertwiningMap (ρS) (ρS)) ∧
      Module.finrank ℂ (IntertwiningMap (ρS) (ρS)) = 1 := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have hirr : Representation.IsIrreducible (ρS) := isIrreducible_refinedExternal B S K H c hn ε D τS hτS
  have hrank : ∀ i, Module.rank ℂ (τS i).obj ≤ Cardinal.aleph0 := fun i => by
    have : IsTopologicalGroup ((G) (B.size i)).Extension := (D (B.size i)).isTopologicalGroup
    have : NeZero n := ⟨fun h => hn (by simp [h])⟩
    have : SecondCountableTopology ((G) (B.size i)).Extension :=
      localSplit_secondCountableTopology _ (D (B.size i))
    have : SecondCountableTopology (leviPreimage (S i) ((G) (B.size i))) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    exact Whittaker.MirabolicRigidity.rank_le_aleph0 _ (τS i).obj.isSmooth (hτS i)
  have hschur := Clifford.finiteDimensional_finrank_end_le_one (ρS) fun φ =>
    (countableDimensionalSchur (ρS) (FiniteTensor.rank_piTensorProduct_le_aleph0 hrank) hirr
      φ).exists
  have := hschur.1
  obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero (ρS) hirr
  have hid : IntertwiningMap.id (ρS) ≠ 0 := fun h => hv (by simpa using DFunLike.congr_fun h v)
  exact ⟨this, le_antisymm hschur.2 (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hid⟩)⟩

/-- The tuples of central elements act on the refined external tensor product through the
product of the central characters of the factors. -/
theorem refinedExternal_apply_of_mem_center
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hωS : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (τS i).obj),
      letI := (D (B.size i)).topology
      (τS i).obj.representation ⟨z, center_le_leviPreimage (S i) _ z.property⟩ v =
        (ωS i z : ℂ) • v)
    (z : (Ẑ).subgroupOf M) (v : PiTensorProduct ℂ fun i => (τS i).obj) :
    (ρS) z v = ((BaseChange.piProductCharacter ωS).comp (refinedCenterCoordinates B S K H c) z :
      ℂ) • v := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  rw [show (ρS) z v = FiniteTensor.external (fun i => (τS i).obj.representation)
      (FiniteTensor.productSubgroupCoordinates Mᵢ z) v from rfl,
    external_apply_eq_prod_smul _ (FiniteTensor.productSubgroupCoordinates Mᵢ z)
      (fun i => (ωS i (refinedCenterCoordinates B S K H c z i) : ℂ))
      (fun i w => hωS i (refinedCenterCoordinates B S K H c z i) w) v]
  simp [BaseChange.piProductCharacter_apply]

include hn mᵢ in
set_option maxHeartbeats 1600000 in
/-- **Endomorphisms of the refined external tensor product on the power tuples.** Under the
hypotheses of `nonempty_equiv_twist_refinedExternal`, if the representations `τS i` are
irreducible and the center of each block cover acts on `τS i` through a character `ωS i`, the
endomorphisms of the restriction of their external tensor product to the power tuples `Q` form a
space of dimension `[M : Z ⊔ Q]`, where `M` is the product of the covered refined Levis and `Z`
its tuples of central elements. -/
theorem finiteDimensional_finrank_end_refinedExternal_eq
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hωS : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (τS i).obj),
      letI := (D (B.size i)).topology
      (τS i).obj.representation ⟨z, center_le_leviPreimage (S i) _ z.property⟩ v =
        (ωS i z : ℂ) • v) :
    FiniteDimensional ℂ (IntertwiningMap ((ρS).comp (Q).subtype) ((ρS).comp (Q).subtype)) ∧
      Module.finrank ℂ (IntertwiningMap ((ρS).comp (Q).subtype) ((ρS).comp (Q).subtype)) =
        ((Ẑ).subgroupOf M ⊔ Q).index := by
  have hone := (finiteDimensional_finrank_end_refinedExternal_eq_one B S K H c hn ε D τS hτS).2
  have hfd := (finiteDimensional_finrank_end_refinedExternal_eq_one B S K H c hn ε D τS hτS).1
  have := finiteIndex_refinedPowerSubgroup B S K H c hn
  have hcommM : ∀ x y : M, x * y * x⁻¹ * y⁻¹ ∈ Q := fun x y =>
    Subgroup.mem_subgroupOf.mpr (commutator_mem_blockCoverPowerSubgroup B K H c x y)
  have : (Q).Normal := CommutatorTwistModel.normal_of_commutator_mem _ hcommM
  have : ((Ẑ).subgroupOf M ⊔ Q).Normal :=
    CommutatorTwistModel.normal_of_commutator_mem _ fun x y => Subgroup.mem_sup_right (hcommM x y)
  have : ((Ẑ).subgroupOf M ⊔ Q).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_right
  have := hfd
  exact Clifford.finiteDimensional_finrank_restriction_end_eq_index (Q) (ρS) ((Ẑ).subgroupOf M)
    hcommM _ (refinedExternal_apply_of_mem_center B S K H c ε D τS ωS hωS)
    (nonempty_equiv_twist_refinedExternal B S K H c hn ε D mᵢ τS hG hskew hrad) hone

end Langlands.KazhdanPatterson

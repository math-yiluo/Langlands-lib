import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Clifford.RestrictionTwistLifting
import Langlands.Covering.KazhdanPatterson.RefinedJacquetPowerTensorMap
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness

/-! # Powers of a refined block tensor and of a covered fine Levi representation

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S` the
flattened shape. The tuples in the product `M` of the covered refined Levis whose block
coordinates lie in the determinant-power preimages form a normal subgroup `Q` of finite index
of `M`, and `fineLeviPowerMap` sends them into the covered Levi of `C`. For genuine
representations `τS i` of the refined Levis that are metaplectic tensor products of the fine
blocks, and a metaplectic tensor product `τB` of all fine blocks,
`exists_piRepresentation_equiv_metaplecticTensor_comp` shows that a power of the pullback of
`τB` to `Q` is isomorphic to `[L : Z ⊔ φ(Q)]` copies of the restriction to `Q` of the external
tensor product of the `τS i`, where `L` is the covered Levi of `C` and `Z` its ambient center.
It assumes that all comparison cochains are trivial, that every fine-block representation is
irreducible, and that the power tuples whose image is central act through the central character
of `τB`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement flattenedLeviProductEquiv flattenedLeviEquiv_embedding)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "M" => Subgroup.pi Set.univ Mᵢ
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf M

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)

/-- The power tuples of refined Levi elements, mapped to the covered fine Levi. -/
def fineLeviPowerMap : Q →* leviPreimage C σ :=
  (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).toMonoidHom.comp
    (refinedPowerToFineLevi B S σ κ H c m hB)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem fineLeviPowerMap_apply (x : Q) :
    (fineLeviPowerMap B S K H c m hB x : (σ).Extension) =
      (blockCoverLift B κ H c σ m x.val.val : (σ).Extension) := rfl

/-- The lift of a tuple of refined Levi elements to the covered fine Levi. -/
def fineLeviLift (w : M) : leviPreimage C σ :=
  Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)
    (fineBlockCoverLift B S σ κ H c m w)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem fineLeviLift_apply (w : M) :
    (fineLeviLift B S K H c m w : (σ).Extension) =
      (blockCoverLift B κ H c σ m w.val : (σ).Extension) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugating a power tuple by a refined Levi tuple is compatible with the lifts. -/
theorem fineLeviLift_conj (w : M) (q : Q) :
    fineLeviLift B S K H c m w * fineLeviPowerMap B S K H c m hB q *
        (fineLeviLift B S K H c m w)⁻¹ =
      fineLeviPowerMap B S K H c m hB
        ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem inferInstance _ q.property w⟩ := by
  apply Subtype.ext
  exact congrArg (fun x : leviPreimage B σ => (x : (σ).Extension))
    (blockCoverLift_conj B n κ H c σ m hA w.val q.val.val q.property)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every element of the covered fine Levi is a lift of a refined Levi tuple up to the
ambient center. -/
theorem exists_fineLeviLift_inv_mul_mem (l : leviPreimage C σ) :
    ∃ w : M, (fineLeviLift B S K H c m w)⁻¹ * l ∈ coveredLeviAmbientCenter C σ := by
  obtain ⟨g', hg'⟩ := l.property
  let g := flattenedLeviProductEquiv F B S g'
  let w : M := ⟨fun i => sectionMap ((G) (B.size i)) ((S i).leviEmbedding F (g i)),
    fun i _ => ⟨g i, rfl⟩⟩
  refine ⟨w, ?_⟩
  have hproj : projection σ (fineLeviLift B S K H c m w : (σ).Extension) =
      projection σ (l : (σ).Extension) := by
    rw [fineLeviLift_apply, ← hg', ← flattenedLeviEquiv_embedding F B S g']
    rfl
  have hker : ((fineLeviLift B S K H c m w)⁻¹ * l : (σ).Extension) ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, Subgroup.coe_inv, map_inv, hproj, inv_mul_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hker
  obtain ⟨a, ha⟩ := hker
  change ((fineLeviLift B S K H c m w)⁻¹ * l : (σ).Extension) ∈ Subgroup.center (σ).Extension
  rw [← ha]
  exact CentralTwoCocycle.inl_mem_center σ a

section Translate

variable {L : Type*} [Group L] {Γ : Type*} [Group Γ] {P : Subgroup Γ} [P.Normal] (φ : P →* L)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (ρ : Representation ℂ Γ V) (ρY : Representation ℂ L Y) (lift : Γ → L)
  (hlift : ∀ w q, lift w * φ q * (lift w)⁻¹ =
    φ ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem inferInstance _ q.property w⟩)

/-- The translate `ρY (lift w)⁻¹ ∘ T ∘ ρ w` of an intertwiner from the restriction of `ρ` to `P`
to the pullback of `ρY` along `φ`, when conjugation by `w` on `P` matches conjugation by
`lift w` through `φ`. -/
def homTranslate (T : IntertwiningMap (ρ.comp P.subtype) (ρY.comp φ)) (w : Γ) :
    IntertwiningMap (ρ.comp P.subtype) (ρY.comp φ) where
  toLinearMap := ρY (lift w)⁻¹ ∘ₗ T.toLinearMap ∘ₗ ρ w
  isIntertwining' q := by
    apply LinearMap.ext
    intro v
    let q' : P := ⟨w * q * w⁻¹, Subgroup.Normal.conj_mem inferInstance _ q.property w⟩
    have h1 : ρ w (ρ q v) = ρ q' (ρ w v) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      change ρ (w * q) v = ρ (w * q * w⁻¹ * w) v
      rw [inv_mul_cancel_right]
    have h2 : T (ρ q' (ρ w v)) = ρY (φ q') (T (ρ w v)) :=
      IntertwiningMap.isIntertwining _ _ T q' (ρ w v)
    have h3 : ρY (lift w)⁻¹ * ρY (φ q') = ρY (φ q) * ρY (lift w)⁻¹ := by
      rw [← map_mul, ← map_mul, ← hlift]
      congr 1
      group
    change ρY (lift w)⁻¹ (T (ρ w (ρ q v))) = ρY (φ q) (ρY (lift w)⁻¹ (T (ρ w v)))
    rw [h1, h2, ← Module.End.mul_apply, h3, Module.End.mul_apply]

theorem homTranslate_apply (T : IntertwiningMap (ρ.comp P.subtype) (ρY.comp φ)) (w : Γ)
    (v : V) : homTranslate φ ρ ρY lift hlift T w v = ρY (lift w)⁻¹ (T (ρ w v)) := rfl

/-- If `ρ` is irreducible and `T` is nonzero, some translate of `T` does not vanish at a given
nonzero vector. -/
theorem exists_homTranslate_apply_ne_zero (hρ : ρ.IsIrreducible)
    (T : IntertwiningMap (ρ.comp P.subtype) (ρY.comp φ)) (hT : T ≠ 0) (x : V) (hx : x ≠ 0) :
    ∃ w : Γ, homTranslate φ ρ ρY lift hlift T w x ≠ 0 := by
  by_contra hne
  have hall : ∀ w, homTranslate φ ρ ρY lift hlift T w x = 0 :=
    fun w => not_not.mp fun h => hne ⟨w, h⟩
  let W : Subrepresentation ρ :=
    { toSubmodule := ⨅ γ : Γ, (LinearMap.ker T.toLinearMap).comap (ρ γ)
      apply_mem_toSubmodule := fun γ' v hv => by
        simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker] at hv ⊢
        intro γ
        rw [← Module.End.mul_apply, ← map_mul]
        exact hv (γ * γ') }
  have hxW : x ∈ W.toSubmodule := by
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker]
    intro γ
    have h := congrArg (ρY (lift γ)) (hall γ)
    rw [homTranslate_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, map_zero] at h
    exact h
  rcases hρ.eq_bot_or_eq_top W with h | h
  · apply hx
    have hx' : x ∈ (⊥ : Subrepresentation ρ).toSubmodule := h ▸ hxW
    exact (Submodule.mem_bot ℂ).mp hx'
  · apply hT
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : v ∈ W.toSubmodule := by
      rw [h]
      exact Submodule.mem_top
    simp only [W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker] at hv
    simpa using hv 1

/-- A pure tensor of nonzero vectors is nonzero. -/
private theorem tprod_ne_zero_of_forall_ne_zero {k : ℕ} {W : Fin k → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (v : ∀ i, W i) (hv : ∀ i, v i ≠ 0) :
    PiTensorProduct.tprod ℂ v ≠ 0 := by
  intro hzero
  choose l hl using fun i => Module.Projective.exists_dual_eq_one ℂ (hv i)
  let L' := PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compLinearMap l)
  have hOne : L' (PiTensorProduct.tprod ℂ v) = 1 := by
    rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    exact Finset.prod_eq_one fun i _ => hl i
  exact one_ne_zero (hOne.symm.trans ((congrArg L' hzero).trans (map_zero _)))

end Translate

section Coinduction

variable (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
  (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))

local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include mᵢ m₀ hS hC hm hmᵢ hm₀ in
/-- The covered determinant-power subgroup of the fine Levi lies in the image of the power
tuples, when all comparison cochains are trivial. -/
theorem coveredLeviPowerSubgroup_le_range_fineLeviPowerMap :
    coveredLeviPowerSubgroup C n σ ≤ (fineLeviPowerMap B S K H c m hB).range := by
  intro z hz
  obtain ⟨y, hy⟩ := flattenedPowerLeviProjection_surjective B S K H c m₀ hC ⟨z, hz⟩
  refine ⟨flattenedPowerToRefinedPower B S K H c mᵢ hS y, ?_⟩
  have h := refinedPowerToFineLevi_flattenedPowerToRefinedPower B S K H c m mᵢ m₀ hB hS hC
    hm hmᵢ hm₀ y
  have hy' := congrArg
    (fun x : coveredLeviPowerSubgroup C n σ => ((x : leviPreimage C σ) : (σ).Extension)) hy
  apply Subtype.ext
  have h4 := congrArg (fun x : (leviPreimage C σ).subgroupOf (leviPreimage B σ) =>
    ((x : leviPreimage B σ) : (σ).Extension)) h
  refine h4.trans ?_
  exact hy'

include hn mᵢ m₀ hS hC hm hmᵢ hm₀ in
/-- The ambient center together with the image of the power tuples has finite index in the
covered fine Levi. -/
theorem finiteIndex_sup_range_fineLeviPowerMap :
    (coveredLeviAmbientCenter C σ ⊔ (fineLeviPowerMap B S K H c m hB).range).FiniteIndex := by
  have := coveredLeviPowerSubgroup_finiteIndex C n σ hn
  exact Subgroup.finiteIndex_of_le
    ((coveredLeviPowerSubgroup_le_range_fineLeviPowerMap B S K H c m hB mᵢ m₀ hS hC
      hm hmᵢ hm₀).trans le_sup_right)

set_option maxHeartbeats 800000 in
/-- A power tuple with trivial lift acts trivially on the external tensor product of genuine
representations. -/
theorem fineLeviPowerMap_ker_le :
    (fineLeviPowerMap B S K H c m hB).ker ≤
      (Representation.asGroupHom ((ρS).comp (Q).subtype)).ker := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  intro q hq
  rw [MonoidHom.mem_ker] at hq ⊢
  let y : ∀ i, powerFactorPreimage B n κ H c i := fun i =>
    ⟨q.val.val i, (mem_blockCoverPowerSubgroup_iff B n κ H c q.val.val).mp q.property i⟩
  let P := localAmbientPowerPresentation B n κ H c σ m hA hB
  have h1 : (coveredLeviPowerEquiv B n σ (P.projection y) : leviPreimage B σ) = 1 := by
    rw [coveredLeviPowerEquiv_projection B n κ H c σ m hA hB y]
    exact Subtype.ext (congrArg (fun x : leviPreimage C σ => (x : (σ).Extension)) hq)
  have h2 : P.projection y = 1 :=
    (coveredLeviPowerEquiv B n σ).injective ((Subtype.ext h1).trans (map_one _).symm)
  obtain ⟨a, ha, hy⟩ := P.kernel_coefficients y h2
  have hcoord : FiniteTensor.productSubgroupCoordinates Mᵢ q.val =
      fun i => leviCoefficientInclusion ((G) (B.size i)) (S i) (a i) :=
    funext fun i => Subtype.ext (by
      have h3 := congrArg Subtype.val (congrFun hy i)
      exact h3)
  refine Units.ext (LinearMap.ext fun v => ?_)
  change FiniteTensor.external (fun i => (τS i).obj.representation)
    (FiniteTensor.productSubgroupCoordinates Mᵢ q.val) v = v
  rw [hcoord, external_scalar_product (fun i => leviCoefficientInclusion ((G) (B.size i)) (S i))
    (fun i => (τS i).obj.representation) ε (fun i a v => (τS i).property a v) a v, ha, map_one,
    Units.val_one, one_smul]

include hn in
/-- The external tensor product of irreducible genuine representations of the refined Levis,
as a representation of the product subgroup, is irreducible. -/
theorem isIrreducible_refinedExternal
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible) :
    Representation.IsIrreducible (ρS) := by
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  have : ∀ i, (τS i).obj.representation.IsIrreducible := hτS
  refine (Clifford.isIrreducible_comp_iff_of_surjective _ ?_ _).mpr ?_
  · intro x
    exact ⟨⟨fun i => (x i).val, fun i _ => (x i).property⟩, rfl⟩
  refine FiniteTensor.isIrreducible_external _ fun i φ => ?_
  have : IsTopologicalGroup ((G) (B.size i)).Extension := (D (B.size i)).isTopologicalGroup
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Finite (rootsOfUnity n F) := inferInstance
  have : SecondCountableTopology ((G) (B.size i)).Extension :=
    localSplit_secondCountableTopology _ (D (B.size i))
  have : SecondCountableTopology (leviPreimage (S i) ((G) (B.size i))) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact (countableDimensionalSchur (τS i).obj.representation
    (Whittaker.MirabolicRigidity.rank_le_aleph0 _ (τS i).obj.isSmooth (hτS i)) (hτS i) φ).exists

include hn in
theorem finiteIndex_refinedPowerSubgroup : (Q).FiniteIndex := by
  have := blockCoverPowerSubgroup_finiteIndex B n κ H c hn
  infer_instance

include hn in
/-- The restriction of the external tensor product to the power tuples is semisimple. -/
theorem isSemisimpleRepresentation_refinedExternal_comp
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible) :
    IsSemisimpleRepresentation ((ρS).comp (Q).subtype) := by
  have := finiteIndex_refinedPowerSubgroup B S K H c hn
  exact FiniteIndexRestriction.isSemisimpleRepresentation_comp _ (Q)
    (isIrreducible_refinedExternal B S K H c hn ε D τS hτS)

include hn in
/-- The restriction of the external tensor product to the power tuples is finitely generated. -/
theorem finite_asModule_refinedExternal_comp
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible) :
    Module.Finite (MonoidAlgebra ℂ (Q)) (Representation.asModule ((ρS).comp (Q).subtype)) := by
  have := finiteIndex_refinedPowerSubgroup B S K H c hn
  exact FiniteIndexRestriction.finite_asModule _ (Q)
    (isIrreducible_refinedExternal B S K H c hn ε D τS hτS)

section Transfer

variable (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "Nᵢ" => fun i => coveredLeviPowerSubgroup (S i) n ((G) (B.size i))
local notation "N₀" => coveredLeviPowerSubgroup C n σ
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "E₀" => coveredLeviBlockPowerTensor C n σ hn (D r) ε
  η₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "Eᵢ" => fun i => coveredLeviBlockPowerTensor (S i) n ((G) (B.size i)) hn
  (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) (αᵢ i)
local notation "p₀" => flattenedPowerLeviProjection B S K H c m₀ hC
local notation "φQ" => fineLeviPowerMap B S K H c m hB

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
  (ρY : Representation ℂ
    (leviPreimage (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))) Y)
  (fᵢ : ∀ i : Fin B.length, letI := (D (B.size i)).topology
    IntertwiningMap
      (coveredLeviBlockPowerTensor (S i) n ((K (B.size i)).pointwiseMul (determinantTwist H c)) hn
        (D (B.size i)) ε (fun j => K ((S i).size j)) H c (mᵢ i)
        (fun a : rootsOfUnity n F => Subtype.ext a.property) (fun j => D ((S i).size j)) (hS i)
        (nestedRankRep B S K H c ε D α i)).obj.representation
      ((τS i).obj.representation.comp
        (coveredLeviPowerSubgroup (S i) n
          ((K (B.size i)).pointwiseMul (determinantTwist H c))).subtype))
  (T : letI : ∀ i, TopologicalSpace ((K (B.size i)).pointwiseMul (determinantTwist H c)).Extension :=
      fun i => (D (B.size i)).topology
    IntertwiningMap
      (((FiniteTensor.external fun i => (τS i).obj.representation).comp
        (FiniteTensor.productSubgroupCoordinates
          (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))))).comp
        ((blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c).subgroupOf
          (Subgroup.pi Set.univ
            (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))))).subtype)
      (ρY.comp (fineLeviPowerMap B S K H c m hB)))

include fᵢ T in
/-- The composite of the nested comparison of power tensors, the maps from the inner power
tensors to the refined Levi representations, and an intertwiner from the power tuples. -/
def refinedPowerTensorLinearMap : letI := (D r).topology; (E₀).obj →ₗ[ℂ] Y :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  letI : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  T.toLinearMap ∘ₗ ((FiniteTensor.externalMap fᵢ).toLinearMap ∘ₗ
    (refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS).toLinearMap)

local notation "Lmap" => refinedPowerTensorLinearMap B S K H c m hB hn ε D mᵢ m₀ hS hC τS α ρY fᵢ T

set_option maxHeartbeats 850000 in
include hm hmᵢ hm₀ in
/-- On a flat determinant-power tuple, the composite map intertwines the flat power tensor with
the given representation of the covered fine Levi. -/
theorem refinedPowerTensorLinearMap_action
    (y : ∀ k, powerFactorPreimage C n η₀ H c k) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation (p₀ y) v) = ρY (p₀ y).val (Lmap v) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  let f' := FiniteTensor.externalMap fᵢ
  let x := flattenedPowerToRefinedPower B S K H c mᵢ hS y
  let y' := refinedRankPowerTuple B S K n H c y
  let zᵢ : ∀ i, coveredLeviPowerSubgroup (S i) n ((G) (B.size i)) := fun i =>
    coveredLeviPowerEquiv (S i) n ((G) (B.size i))
      ((localAmbientPowerPresentation (S i) n ((η) i) H c ((G) (B.size i))
        (mᵢ i) hA (hS i)).projection (y' i))
  have h1 : t ((E₀).obj.representation (p₀ y) v) =
      FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation) zᵢ (t v) :=
    refinedBlockPowerTensorEquiv_apply_action B S K hn H c ε D α m₀ mᵢ hC hS y v
  have h2 : f' (FiniteTensor.external (fun i => ((Eᵢ) i).obj.representation) zᵢ (t v)) =
      FiniteTensor.external (fun i => (τS i).obj.representation.comp ((Nᵢ) i).subtype) zᵢ
        (f' (t v)) :=
    LinearMap.congr_fun (f'.isIntertwining' zᵢ) (t v)
  have hcoord : (fun i => ((Nᵢ) i).subtype (zᵢ i)) =
      FiniteTensor.productSubgroupCoordinates Mᵢ x.val :=
    funext fun _ => Subtype.ext rfl
  have h3 : FiniteTensor.external (fun i => (τS i).obj.representation.comp ((Nᵢ) i).subtype) zᵢ
      (f' (t v)) = FiniteTensor.external (fun i => (τS i).obj.representation)
        (FiniteTensor.productSubgroupCoordinates Mᵢ x.val) (f' (t v)) :=
    (LinearMap.congr_fun (external_comp_apply (fun i => (τS i).obj.representation)
      (fun i => ((Nᵢ) i).subtype) zᵢ) (f' (t v))).trans
      (congrArg (fun a => FiniteTensor.external (fun i => (τS i).obj.representation) a
        (f' (t v))) hcoord)
  have h4 : T (FiniteTensor.external (fun i => (τS i).obj.representation)
      (FiniteTensor.productSubgroupCoordinates Mᵢ x.val) (f' (t v))) =
        ρY (φQ x) (T (f' (t v))) :=
    LinearMap.congr_fun (T.isIntertwining' x) (f' (t v))
  have h5 : refinedPowerToFineLevi B S σ κ H c m hB x =
      (Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)).symm (p₀ y).val :=
    refinedPowerToFineLevi_flattenedPowerToRefinedPower B S K H c m mᵢ m₀ hB hS hC hm hmᵢ hm₀ y
  have h6 : φQ x = (p₀ y).val := by
    change Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)
      (refinedPowerToFineLevi B S σ κ H c m hB x) = _
    rw [h5]
    exact MulEquiv.apply_symm_apply _ _
  change T (f' (t ((E₀).obj.representation (p₀ y) v))) = ρY (p₀ y).val (T (f' (t v)))
  exact (congrArg T ((congrArg f' h1).trans (h2.trans h3))).trans
    (h4.trans (congrArg (fun l => ρY l (T (f' (t v)))) h6))

set_option maxHeartbeats 400000 in
include hm hmᵢ hm₀ in
/-- The composite map intertwines the flat power tensor with the given representation at every
element of the covered flat power subgroup. -/
theorem refinedPowerTensorLinearMap_map (z : N₀) (v : letI := (D r).topology; (E₀).obj) :
    letI := (D r).topology
    Lmap ((E₀).obj.representation z v) = ρY z.val (Lmap v) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  (flattenedPowerLeviProjection_surjective B S K H c m₀ hC z).elim fun y hy =>
    (congrArg (fun w => Lmap ((E₀).obj.representation w v)) hy.symm).trans
      ((refinedPowerTensorLinearMap_action B S K H c m hB hn ε D mᵢ m₀ hS hC hm hmᵢ hm₀ τS α
        ρY fᵢ T y v).trans (congrArg (fun w : N₀ => ρY w.val (Lmap v)) hy))

include hm hmᵢ hm₀ in
/-- The maps from the inner power tensors and an intertwiner from the power tuples assemble to
a map from the flat power tensor to the restriction of the given representation. -/
def refinedPowerTensorMap :
    letI := (D r).topology
    IntertwiningMap (E₀).obj.representation (ρY.comp (N₀).subtype) :=
  letI : TopologicalSpace (σ).Extension := (D r).topology
  { toLinearMap := Lmap
    isIntertwining' := fun z => LinearMap.ext
      (refinedPowerTensorLinearMap_map B S K H c m hB hn ε D mᵢ m₀ hS hC hm hmᵢ hm₀ τS α
        ρY fᵢ T z) }

/-- On the image of a pure tensor, the composite map is the given intertwiner at the pure
tensor of the images under the inner maps. -/
theorem refinedPowerTensorLinearMap_symm_tprod
    (v : ∀ i, ((Eᵢ) i).obj) :
    Lmap ((refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS).symm
      (PiTensorProduct.tprod ℂ v)) = T (PiTensorProduct.tprod ℂ fun i => fᵢ i (v i)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  have h : t (t.symm (PiTensorProduct.tprod ℂ v)) = PiTensorProduct.tprod ℂ v :=
    t.apply_symm_apply _
  change T (FiniteTensor.externalMap fᵢ (t (t.symm (PiTensorProduct.tprod ℂ v)))) = _
  exact (congrArg (fun u => T (FiniteTensor.externalMap fᵢ u)) h).trans
    (congrArg T (FiniteTensor.externalMap_tprod fᵢ v))

set_option maxHeartbeats 850000 in
include hm hmᵢ hm₀ in
/-- A nonzero intertwiner from the power tuples, together with nonzero maps from the inner power
tensors, produces a nonzero map from the flat power tensor to the restriction of the given
representation. -/
theorem exists_refinedPowerTensorMap_ne_zero
    (hτS : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible)
    (hfᵢ : ∀ i, ∃ v, fᵢ i v ≠ 0) (hT : T ≠ 0) :
    letI := (D r).topology
    ∃ f₀ : IntertwiningMap (E₀).obj.representation (ρY.comp (N₀).subtype), f₀ ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  choose v hv using hfᵢ
  have hx := tprod_ne_zero_of_forall_ne_zero (fun i => fᵢ i (v i)) hv
  obtain ⟨w, hw⟩ := exists_homTranslate_apply_ne_zero (φQ) (ρS) ρY
    (fineLeviLift B S K H c m) (fineLeviLift_conj B S K H c m hB)
    (isIrreducible_refinedExternal B S K H c hn ε D τS hτS) T hT _ hx
  refine ⟨refinedPowerTensorMap B S K H c m hB hn ε D mᵢ m₀ hS hC hm hmᵢ hm₀ τS α ρY fᵢ
    (homTranslate (φQ) (ρS) ρY (fineLeviLift B S K H c m) (fineLeviLift_conj B S K H c m hB) T w),
    fun h0 => hw ?_⟩
  have h := congrArg (fun f => f ((refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS).symm
    (PiTensorProduct.tprod ℂ v))) h0
  exact (refinedPowerTensorLinearMap_symm_tprod B S K H c m hB hn ε D mᵢ m₀ hS hC τS α ρY fᵢ
    _ v).symm.trans h

set_option maxHeartbeats 1600000 in
include hm hmᵢ hm₀ in
/-- Assume that all comparison cochains are trivial, that the covers satisfy the torus law with
`H` skew-symmetric with radical the `n`-th powers and `0 < r`, and that every fine-block
representation `α k` is irreducible. Let `ρY` be an irreducible representation of the covered fine Levi on which
the ambient center acts through the character of a metaplectic tensor product `τB` of the `α k`. If
some nonzero intertwiner goes from the external tensor product of the refined Levi
representations, restricted to the power tuples, to the pullback of `ρY`, then there is a
nonzero intertwiner from `ρY` to `τB`. -/
theorem exists_intertwiningMap_metaplecticTensor_of_ne_zero (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hY : ρY.IsIrreducible)
    (hYω : ∀ (z : coveredLeviAmbientCenter C σ) (y : Y),
      ρY z y = (coveredLeviCenterCharacter C σ ω z : ℂ) • y)
    (hT : T ≠ 0) :
    letI := (D r).topology
    ∃ F : IntertwiningMap ρY τB.obj.representation, F ≠ 0 := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  let instC : ∀ k, TopologicalSpace ((G) ((C).size k)).Extension :=
    fun k => (D ((C).size k)).topology
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Finite (rootsOfUnity n F) := inferInstance
  choose fS xS hxS using fun i => (hτS i).2.2
  obtain ⟨f₀, hf₀⟩ := exists_refinedPowerTensorMap_ne_zero B S K H c m hB hn ε D mᵢ m₀ hS hC
    hm hmᵢ hm₀ τS α ρY (fun i => SmoothRep.hom (fS i)) T (fun i => (hτS i).1)
    (fun i => ⟨xS i, hxS i⟩) hT
  obtain ⟨-, hω, fB, xB, hxB⟩ := hτB
  have : (blockCoverPowerSubgroup C n η₀ H c).FiniteIndex :=
    blockCoverPowerSubgroup_finiteIndex C n η₀ H c hn
  have : (N₀).FiniteIndex := coveredLeviPowerSubgroup_finiteIndex C n σ hn
  have hfB : SmoothRep.hom fB ≠ 0 := fun h0 => hxB (by rw [h0]; rfl)
  obtain ⟨P, hP⟩ := Clifford.exists_intertwining_comp_subtype (N₀)
    (blockCoverPowerSubgroup C n η₀ H c) _
    (isIrreducible_blockCoverExternal C ε η₀ H c (fun k => D ((C).size k)) α hα)
    (E₀).obj.representation
    (exists_coveredLeviBlockPowerTensor_eq C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α)
    (blockCoverLift C η₀ H c σ m₀)
    (coveredLeviBlockPowerTensor_conj C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α)
    ρY hY τB.obj.representation f₀ hf₀ (SmoothRep.hom fB) hfB
  have : (coveredLeviAmbientCenter C σ ⊔ N₀).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_right
  have : (coveredLeviAmbientCenter C σ ⊔ N₀).Normal := Subgroup.sup_normal _ _
  have hτ : ∀ (k : Fin (C).length) (t u : Fin ((C).size k) → Fˣ),
      twistedBlockCocycle C η₀ H c k (diagonalUnits t, diagonalUnits u) = torusPairing H c t u :=
    fun k => hG ((C).size k)
  exact Clifford.exists_intertwining_of_restriction_symm (N₀) (coveredLeviAmbientCenter C σ)
    (commutatorElement_mem_coveredLeviPowerSubgroup C n σ)
    (blockScalarTwist C c η₀ H σ ε.val)
    (fun μ => sup_le
      (fun y hy => blockScalarTwist_eq_one_of_mem_center C c η₀ H σ m₀ ε.val μ y hy)
      (fun y hy => blockScalarTwist_eq_one_of_mem_power C c η₀ H σ ε.val hτ hskew n hn hA μ y hy))
    (mem_sup_of_blockScalarTwist_eq_one C c η₀ H σ ε.val hτ hskew n hn hA hr (hG r) hrad
      ε.property)
    τB.obj.representation ρY (coveredLeviCenterCharacter C σ ω)
    (fun z v => hω (coveredLeviAmbientCenterEquiv C σ z) v) hYω
    (nonempty_equiv_twist_blockScalarTwist C c η₀ H σ m₀ ε.val τB.obj.representation
      (fun a v => τB.property a v))
    P hP

set_option maxHeartbeats 1600000 in
include hm hmᵢ hm₀ in
/-- **Power comparison on the covered fine Levi.** Assume that all comparison cochains are
trivial, that the covers satisfy the torus law with `H` skew-symmetric with radical the `n`-th
powers and `0 < r`. Let `τB` be a metaplectic tensor product, with central character `ω`, of irreducible
fine-block representations `α k`, and let the refined Levi representations `τS i` be metaplectic
tensor products of the same blocks grouped along the refinement. If the power tuples
whose lift is central act on the external tensor product of the `τS i` through `ω`, then for
some `k` the product of `k` copies of the pullback of `τB` to the power tuples is isomorphic to
the product of `[L : Z ⊔ φ(Q)]` copies of the restriction of the external tensor product, where
`L` is the covered fine Levi, `Z` its ambient center and `φ` the map of power tuples into `L`. -/
theorem exists_piRepresentation_equiv_metaplecticTensor_comp (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB)
    (hcompat : ∀ (q : Q) (hq : φQ q ∈ coveredLeviAmbientCenter C σ)
      (v : PiTensorProduct ℂ fun i => (τS i).obj),
      (ρS) q v = (coveredLeviCenterCharacter C σ ω ⟨φQ q, hq⟩ : ℂ) • v) :
    letI := (D r).topology
    ∃ k : ℕ, Nonempty (Representation.Equiv
      (Clifford.piRepresentation fun _ : Fin k => τB.obj.representation.comp (φQ))
      (Clifford.piRepresentation fun _ : Fin (coveredLeviAmbientCenter C σ ⊔ (φQ).range).index =>
        (ρS).comp (Q).subtype)) := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  have hZ : coveredLeviAmbientCenter C σ ≤ Subgroup.center (leviPreimage C σ) :=
    fun z hz => Subgroup.mem_center_iff.mpr fun g =>
      Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hz) g.val)
  have hτS' : ∀ i, letI := (D (B.size i)).topology; (τS i).obj.IsIrreducible :=
    fun i => (hτS i).1
  have := finiteIndex_sup_range_fineLeviPowerMap B S K H c m hB hn mᵢ m₀ hS hC hm hmᵢ hm₀
  exact Clifford.exists_piRepresentation_equiv_comp_of_descent (coveredLeviAmbientCenter C σ)
    (φQ) (ρS) hZ (coveredLeviCenterCharacter C σ ω) (fineLeviLift B S K H c m)
    (fineLeviLift_conj B S K H c m hB) (exists_fineLeviLift_inv_mul_mem B S K H c m)
    (fineLeviPowerMap_ker_le B S K H c m hB ε D τS) hcompat
    (isSemisimpleRepresentation_refinedExternal_comp B S K H c hn ε D τS hτS')
    (finite_asModule_refinedExternal_comp B S K H c hn ε D τS hτS')
    τB.obj.representation hτB.1
    (fun _ _ _ ρY hY hYω T hT =>
      exists_intertwiningMap_metaplecticTensor_of_ne_zero B S K H c m hB hn ε D mᵢ m₀ hS hC
        hm hmᵢ hm₀ τS α ρY T hr hG hskew hrad ωS hτS hα ω τB hτB hY hYω hT)

end Transfer

end Coinduction

end Langlands.KazhdanPatterson

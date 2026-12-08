import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentral
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # Central power tuples from a flattened metaplectic tensor product

Let `B` be a block shape of `r`, `S` a refinement of its blocks and `C = B.flatten S` the
flattened shape. Let `α` be a family of irreducible genuine representations of the covers of the
fine blocks, let each `τS i` be a metaplectic tensor product of the `α` in the block `i`, with
central character `ωS i`, and let `τB` be a metaplectic tensor product of all of `α` on the
covered Levi of `C`, with central character `ω`. With trivial comparison cochains, the covers
satisfying the torus law with `H` skew-symmetric with radical the `n`-th powers, and `0 < r`, the
compatibility `RefinedPowerCentralCompatible` of the `τS i` with `ω` holds
(`refinedPowerCentralCompatible_of_flatten`).

The proof takes a power tuple `q` whose image `z = fineLeviPowerMap q` in the covered fine Levi
belongs to the centre of the ambient cover (`coveredLeviAmbientCenter`), so that `ω z` is
defined; centrality in the covered fine Levi alone is weaker and does not suffice. A central
element of the ambient cover that is a determinant power in the coarse blocks is a determinant
power in the fine blocks (`center_inf_powerLeviPreimage` for both shapes), so `z` is the
projection of a tuple `y` of fine determinant-power elements. The nested assembly of `y` is a
power tuple with the same image as `q`, hence acting on the external tensor product of the `τS i`
as `q` does (`fineLeviPowerMap_ker_le`); its coordinates are central and act through the `ωS i`.
Every coordinate of `y` is central in its block cover, so it acts on the irreducible `α k` by a
scalar (`exists_centralCharacter_of_irreducible_localCover`), and `z` acts on the flat power
tensor by the product `s` of these scalars. The nonzero power-tensor map of `τB` gives `s = ω z`,
and the comparison of the flat and nested power tensors
(`refinedBlockPowerTensorEquiv_apply_action`) with the nonzero power-tensor maps of the `τS i`
gives `s = ∏ i, ωS i`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

/-- A pure tensor of nonzero vectors is nonzero. -/
private theorem tprod_ne_zero_of_forall_ne_zero' {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0) :
    PiTensorProduct.tprod ℂ v ≠ 0 := by
  have hφ (i : ι) : ∃ φ : V i →ₗ[ℂ] ℂ, φ (v i) = 1 :=
    Module.Projective.exists_dual_eq_one ℂ (hv i)
  choose φ hφ using hφ
  let f : PiTensorProduct ℂ V →ₗ[ℂ] ℂ :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ ι ℂ).compLinearMap φ)
  have hf : f (PiTensorProduct.tprod ℂ v) = 1 := by simp [f, hφ]
  intro hz
  rw [hz, map_zero] at hf
  exact zero_ne_one hf

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : Geometric.BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

set_option quotPrecheck false

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "σ" => (G) r
local notation "C" => B.flatten S
local notation "κ" => fun i => K (B.size i)
local notation "hA" => (fun a : rootsOfUnity n F => Subtype.ext a.property)
local notation "Mᵢ" => fun i => leviPreimage (S i) ((G) (B.size i))
local notation "Q" => (blockCoverPowerSubgroup B n κ H c).subgroupOf (Subgroup.pi Set.univ Mᵢ)

variable (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (hB : 0 < B.length)
  (hn : (n : F) ≠ 0)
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
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

local notation "η" => fun i j => K ((S i).size j)
local notation "η₀" => fun k => K ((C).size k)
local notation "αᵢ" => nestedRankRep B S K H c ε D α
local notation "φQ" => fineLeviPowerMap B S K H c m hB
local notation "E₀" => coveredLeviBlockPowerTensor C n σ hn (D r) ε
  η₀ H c m₀ hA (fun k => D ((C).size k)) hC α
local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

set_option maxHeartbeats 3200000 in
include hm hmᵢ hm₀ in
/-- **Compatibility of the refined Levi representations with a flattened tensor product.** Let
the `τS i` be metaplectic tensor products, with central characters `ωS i`, of the irreducible
fine-block representations `α` in the blocks of `B`, and let `τB` be a metaplectic tensor product
of all of `α`, with central character `ω`, on the covered Levi of the flattened shape. Assume
that all comparison cochains are trivial, that the covers satisfy the torus law with `H`
skew-symmetric with radical the `n`-th powers, and that `0 < r`. Then every power tuple `q`
whose image `z = fineLeviPowerMap q` in the covered fine Levi belongs to the centre of the
ambient cover (`coveredLeviAmbientCenter`) acts on the external tensor product of the `τS i` by
the scalar `ω z`. -/
theorem refinedPowerCentralCompatible_of_flatten (hr : 0 < r)
    (hG : ∀ (s : ℕ) (t u : Fin s → Fˣ),
      (G) s (GeneralLinear.Iwasawa.diagonalUnits t, GeneralLinear.Iwasawa.diagonalUnits u) =
        torusPairing H c t u)
    (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ u : Fˣ, u ^ n = a)
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n ((G) (B.size i)) hn (D (B.size i)) ε
      ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i) ((αᵢ) i) (ωS i) (τS i))
    (hα : ∀ k, letI := (D ((C).size k)).topology; (α k).obj.IsIrreducible)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τB : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε C)
    (hτB : IsGenuineMetaplecticTensorProduct C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α ω τB) :
    RefinedPowerCentralCompatible B S K H c m hB ε D τS ω := by
  intro q hq v
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension :=
    fun i => (D (B.size i)).topology
  let instC : ∀ k, TopologicalSpace ((G) ((C).size k)).Extension :=
    fun k => (D ((C).size k)).topology
  -- the image `z` of `q` is central in the ambient cover and a determinant power in the coarse
  -- blocks
  have hzc : ((φQ q : leviPreimage C σ) : (σ).Extension) ∈ Subgroup.center (σ).Extension :=
    Subgroup.mem_subgroupOf.mp hq
  let x : ∀ i, ((G) (B.size i)).Extension := q.val.val
  have hxQ : x ∈ blockCoverPowerSubgroup B n κ H c := q.property
  let y₁ : ∀ i, powerFactorPreimage B n κ H c i := fun i =>
    ⟨x i, (mem_blockCoverPowerSubgroup_iff B n κ H c x).mp hxQ i⟩
  have hzB : ((φQ q : leviPreimage C σ) : (σ).Extension) ∈ powerLeviPreimage B n σ := by
    have h := (mem_coveredLeviPowerSubgroup_iff B n σ _).mp
      (coveredLeviPowerEquiv B n σ
        ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y₁)).property
    rw [coveredLeviPowerEquiv_projection B n κ H c σ m hA hB y₁] at h
    rw [fineLeviPowerMap_apply]
    exact h
  -- hence a determinant power in the fine blocks
  have hzC : ((φQ q : leviPreimage C σ) : (σ).Extension) ∈ powerLeviPreimage C n σ := by
    have h : ((φQ q : leviPreimage C σ) : (σ).Extension) ∈
        Subgroup.center (σ).Extension ⊓ powerLeviPreimage B n σ := ⟨hzc, hzB⟩
    rw [center_inf_powerLeviPreimage B n σ H c (hG r) hr hskew hn hA hrad,
      ← center_inf_powerLeviPreimage C n σ H c (hG r) hr hskew hn hA hrad] at h
    exact h.2
  have hzN : φQ q ∈ coveredLeviPowerSubgroup C n σ :=
    (mem_coveredLeviPowerSubgroup_iff C n σ _).mpr hzC
  -- a flat tuple `y` projecting to `z`, and its nested assembly `x'`
  obtain ⟨y, hy⟩ := flattenedPowerLeviProjection_surjective B S K H c m₀ hC ⟨φQ q, hzN⟩
  let x' : Q := flattenedPowerToRefinedPower B S K H c mᵢ hS y
  have h5 := refinedPowerToFineLevi_flattenedPowerToRefinedPower B S K H c m mᵢ m₀ hB hS hC
    hm hmᵢ hm₀ y
  have h6 : φQ x' = φQ q := by
    change Subgroup.subgroupOfEquivOfLe (leviPreimage_flatten_le B S σ)
      (refinedPowerToFineLevi B S σ κ H c m hB x') = _
    rw [h5]
    exact (MulEquiv.apply_symm_apply _ _).trans (congrArg Subtype.val hy)
  -- `q` and `x'` act in the same way
  have hker : q⁻¹ * x' ∈ (fineLeviPowerMap B S K H c m hB).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h6, inv_mul_cancel]
  have hρ1 := congrArg Units.val
    (MonoidHom.mem_ker.mp (fineLeviPowerMap_ker_le B S K H c m hB ε D τS hker))
  have hqx : (ρS) q v = (ρS) x' v := by
    have h1 : ((ρS).comp (Q).subtype) (q⁻¹ * x') = 1 := hρ1
    have h2 : ((ρS).comp (Q).subtype) x' = ((ρS).comp (Q).subtype) q := by
      rw [show x' = q * (q⁻¹ * x') by group, map_mul, h1, mul_one]
    exact (LinearMap.congr_fun h2 v).symm
  -- the coordinates of `x'` are central and act through the `ωS i`
  have hx'c : (blockCoverLift B κ H c σ m x'.val.val : (σ).Extension) ∈
      Subgroup.center (σ).Extension := by
    rw [← fineLeviPowerMap_apply B S K H c m hB x', h6]
    exact hzc
  have hcen : ∀ i, x'.val.val i ∈ Subgroup.center ((G) (B.size i)).Extension :=
    mem_center_of_blockCoverLift_mem_center B n κ H c σ m hA x'.val.val x'.property hx'c
  let z' : ∀ i, Subgroup.center ((G) (B.size i)).Extension := fun i => ⟨x'.val.val i, hcen i⟩
  have hρ' : (ρS) x' v = (∏ i, (ωS i (z' i) : ℂ)) • v :=
    external_apply_eq_prod_smul _ _ _ (fun i w => (hτS i).2.1 (z' i) w) v
  -- the coordinates of `y` are central and act by scalars on the `α k`
  have hyc : ∀ k, ((y k : ((G) ((C).size k)).Extension)) ∈
      Subgroup.center ((G) ((C).size k)).Extension := by
    have hlift := coveredLeviPowerEquiv_projection C n η₀ H c σ m₀ hA hC y
    have hval : ((flattenedPowerLeviProjection B S K H c m₀ hC y : leviPreimage C σ) :
        (σ).Extension) = ((φQ q : leviPreimage C σ) : (σ).Extension) :=
      congrArg (fun w : coveredLeviPowerSubgroup C n σ => ((w : leviPreimage C σ) : (σ).Extension))
        hy
    have hc' : (blockCoverLift C η₀ H c σ m₀ (fun k => (y k : ((G) ((C).size k)).Extension)) :
        (σ).Extension) ∈ Subgroup.center (σ).Extension := by
      rw [← hlift]
      exact hval ▸ hzc
    exact mem_center_of_blockCoverLift_mem_center C n η₀ H c σ m₀ hA _
      ((mem_blockCoverPowerSubgroup_iff C n η₀ H c _).mpr fun k => (y k).property) hc'
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : Countable (rootsOfUnity n F) := Finite.to_countable
  have hχ := fun k => exists_centralCharacter_of_irreducible_localCover ((G) ((C).size k))
    (D ((C).size k)) (α k).obj (hα k)
  choose χ hχ using hχ
  let s : ℂ := ∏ k, (χ k ⟨_, hyc k⟩ : ℂ)
  have hE₀ : ∀ w : (E₀).obj, (E₀).obj.representation
      (flattenedPowerLeviProjection B S K H c m₀ hC y) w = s • w := by
    intro w
    have h := coveredLeviBlockPowerTensor_apply C n σ hn (D r) ε η₀ H c m₀ hA
      (fun k => D ((C).size k)) hC α y
    change (E₀).obj.representation (coveredLeviPowerEquiv C n σ
      ((localAmbientPowerPresentation C n η₀ H c σ m₀ hA hC).projection y)) w = s • w
    rw [h]
    exact external_apply_eq_prod_smul _ _ _ (fun k w => hχ k ⟨_, hyc k⟩ w) w
  -- the power-tensor map of `τB` gives `s = ω z`
  obtain ⟨-, hωB, fB, x₀, hx₀⟩ := hτB
  have hpy : ((flattenedPowerLeviProjection B S K H c m₀ hC y : coveredLeviPowerSubgroup C n σ) :
      leviPreimage C σ) = ⟨((⟨_, hzc⟩ : Subgroup.center (σ).Extension) : (σ).Extension),
        center_le_leviPreimage C σ hzc⟩ := by
    rw [hy]
  have hres : ∀ (k : coveredLeviPowerSubgroup C n σ) (w : τB.obj),
      ((coveredLeviPowerRestriction C n σ (D r) ε).obj τB).obj.representation k w =
        τB.obj.representation (k : leviPreimage C σ) w := fun _ _ => rfl
  have h2B := IntertwiningMap.isIntertwining _ _ (SmoothRep.hom fB)
    (flattenedPowerLeviProjection B S K H c m₀ hC y) x₀
  have h3B : SmoothRep.hom fB (s • x₀) = (ω ⟨_, hzc⟩ : ℂ) • SmoothRep.hom fB x₀ :=
    (congrArg (SmoothRep.hom fB) (hE₀ x₀)).symm.trans (h2B.trans ((hres _ _).trans
      ((congrArg (fun k => τB.obj.representation k (SmoothRep.hom fB x₀)) hpy).trans
        (hωB _ _))))
  have hsB : s • SmoothRep.hom fB x₀ = (ω ⟨_, hzc⟩ : ℂ) • SmoothRep.hom fB x₀ :=
    (map_smul (SmoothRep.hom fB) s x₀).symm.trans h3B
  have hsω : s = ω ⟨_, hzc⟩ := smul_left_injective ℂ hx₀ hsB
  -- the nested power tensors and the power-tensor maps of the `τS i` give `s = ∏ i, ωS i`
  let y' := refinedRankPowerTuple B S K n H c y
  let zᵢ : ∀ i, coveredLeviPowerSubgroup (S i) n ((G) (B.size i)) := fun i =>
    coveredLeviPowerEquiv (S i) n ((G) (B.size i))
      ((localAmbientPowerPresentation (S i) n ((η) i) H c ((G) (B.size i))
        (mᵢ i) hA (hS i)).projection (y' i))
  let t := refinedBlockPowerTensorEquiv B S K hn H c ε D α m₀ mᵢ hC hS
  have hnest : ∀ w, FiniteTensor.external (fun i => (coveredLeviBlockPowerTensor (S i) n
      ((G) (B.size i)) hn (D (B.size i)) ε ((η) i) H c (mᵢ i) hA (fun j => D ((S i).size j))
      (hS i) ((αᵢ) i)).obj.representation) zᵢ (t w) = s • t w := fun w =>
    (refinedBlockPowerTensorEquiv_apply_action B S K hn H c ε D α m₀ mᵢ hC hS y w).symm.trans
      ((congrArg t (hE₀ w)).trans (map_smul t s w))
  choose fS xS hxS using fun i => (hτS i).2.2
  let f' := FiniteTensor.externalMap fun i => SmoothRep.hom (fS i)
  let w₀ := t.symm (PiTensorProduct.tprod ℂ xS)
  have hfu : f' (t w₀) ≠ 0 := by
    have e1 : t w₀ = PiTensorProduct.tprod ℂ xS := t.apply_symm_apply _
    have e2 := FiniteTensor.externalMap_tprod (fun i => SmoothRep.hom (fS i)) xS
    intro h0
    exact tprod_ne_zero_of_forall_ne_zero' _ hxS (e2.symm.trans ((congrArg f' e1).symm.trans h0))
  have h7 := IntertwiningMap.isIntertwining _ _ f' zᵢ (t w₀)
  have h8 : f' (s • t w₀) = (∏ i, (ωS i (z' i) : ℂ)) • f' (t w₀) :=
    (congrArg f' (hnest _)).symm.trans (h7.trans
      (external_apply_eq_prod_smul _ _ _ (fun i w => (hτS i).2.1 (z' i) w) _))
  have hsS : s • f' (t w₀) = (∏ i, (ωS i (z' i) : ℂ)) • f' (t w₀) :=
    (map_smul f' s _).symm.trans h8
  have hsS' : s = ∏ i, (ωS i (z' i) : ℂ) := smul_left_injective ℂ hfu hsS
  -- conclusion
  have hzeq : (⟨_, hzc⟩ : Subgroup.center (σ).Extension) =
      coveredLeviAmbientCenterEquiv C σ ⟨φQ q, hq⟩ := by
    apply Subtype.ext
    rw [coe_coveredLeviAmbientCenterEquiv]
  have hω' : coveredLeviCenterCharacter C σ ω ⟨φQ q, hq⟩ = ω ⟨_, hzc⟩ := by
    rw [coveredLeviCenterCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hzeq]
  refine hqx.trans (hρ'.trans ?_)
  rw [← hsS', hsω, hω']

end Langlands.KazhdanPatterson

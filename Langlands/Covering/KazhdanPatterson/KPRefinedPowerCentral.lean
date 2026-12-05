import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCoinduction

/-! # Central power tuples act through the ambient central character

Let `B` be a block shape of `r`. If the lift to the covered Levi of `B` of a tuple of
determinant-power block elements is central in the ambient cover, then every coordinate of the
tuple is central in its own block cover (`mem_center_of_blockCoverLift_mem_center`). Conjugate
the tuple by a tuple supported in one block: centrality and `blockCoverLift_conj` give equal
lifts, injectivity of the cocycle comparison gives equal assembled elements, and comparing the
matrix coordinates and cancelling the unchanged coefficients gives equality in the chosen block.

Consequently, for a refinement `S` of `B`, genuine representations `τS i` of the covered refined
Levis on which the centres of the block covers act through characters `ωS i`, and a metaplectic
tensor product `τC` with central character `ω` of block representations `X i` with the same
central characters `ωS i`, the power tuples whose image in the covered fine Levi is central act
on the external tensor product of the `τS i` through `ω`
(`refinedExternal_apply_of_mem_coveredLeviAmbientCenter`). The predicate
`RefinedPowerCentralCompatible` names this property, which is the compatibility hypothesis of
`exists_piRepresentation_equiv_metaplecticTensor_comp`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Representation
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

/-- If every factor of a tuple acts by a scalar, the tuple acts on the external tensor product
by the product of the scalars. -/
theorem external_apply_eq_prod_smul {ι : Type*} [Fintype ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (Γ i) (V i)) (g : ∀ i, Γ i) (a : ι → ℂ)
    (h : ∀ i (w : V i), ρ i (g i) w = a i • w) (t : PiTensorProduct ℂ V) :
    FiniteTensor.external ρ g t = (∏ i, a i) • t := by
  have key : FiniteTensor.external ρ g = (∏ i, a i) • LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro w
    simp only [LinearMap.compMultilinearMap_apply, FiniteTensor.external_tprod, h,
      LinearMap.smul_apply, LinearMap.id_apply]
    exact MultilinearMap.map_smul_univ _ _ _
  rw [key]
  rfl

section BlockLift

variable {F : Type*} [Field F] {A : Type*} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))

/-- If the lift of a tuple of determinant-power blocks is central in the ambient cover, then
every block coordinate is central in its block cover. -/
theorem mem_center_of_blockCoverLift_mem_center (hexp : ∀ a : A, a ^ e = 1)
    (x : ∀ i, (twistedBlockCocycle B κ H c i).Extension)
    (hx : x ∈ blockCoverPowerSubgroup B e κ H c)
    (hz : (blockCoverLift B κ H c σ m x : σ.Extension) ∈ Subgroup.center σ.Extension)
    (i : Fin B.length) : x i ∈ Subgroup.center (twistedBlockCocycle B κ H c i).Extension := by
  classical
  rw [Subgroup.mem_center_iff]
  intro g
  let w : ∀ j, (twistedBlockCocycle B κ H c j).Extension := Pi.mulSingle i g
  have h1 : blockCoverLift B κ H c σ m (w * x * w⁻¹) = blockCoverLift B κ H c σ m x := by
    rw [← blockCoverLift_conj B e κ H c σ m hexp w x hx]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.mem_center_iff.mp hz, mul_inv_cancel_right]
  have h2 : blockAssembly B κ H c (w * x * w⁻¹) = blockAssembly B κ H c x :=
    m.injective (fun _ _ h => h) (B.leviEmbedding_injective F) (congrArg Subtype.val h1)
  have hw : ∀ j, j ≠ i → (w * x * w⁻¹) j = x j := by
    intro j hj
    change w j * x j * (w j)⁻¹ = x j
    rw [show w j = 1 by simp [w, Pi.mulSingle_eq_of_ne hj], one_mul, inv_one, mul_one]
  have hwi : (w * x * w⁻¹) i = g * x i * g⁻¹ := by
    change w i * x i * (w i)⁻¹ = _
    rw [show w i = g by simp [w]]
  have hright : (g * x i * g⁻¹).right = (x i).right := by
    rw [← hwi]
    exact congrFun (congrArg NormalizedTwoCocycle.Extension.right h2) i
  have hleft : (g * x i * g⁻¹).left = (x i).left := by
    have h3 := congrArg NormalizedTwoCocycle.Extension.left h2
    change ∏ j, ((w * x * w⁻¹) j).left = ∏ j, (x j).left at h3
    rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
      Finset.prod_congr rfl fun j hj => congrArg NormalizedTwoCocycle.Extension.left
        (hw j (Finset.mem_compl.mp hj ∘ Finset.mem_singleton.mpr)), hwi] at h3
    exact mul_right_cancel h3
  have hconj : g * x i * g⁻¹ = x i := NormalizedTwoCocycle.Extension.ext hleft hright
  calc g * x i = g * x i * g⁻¹ * g := by group
    _ = x i * g := by rw [hconj]

end BlockLift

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
  (τS : ∀ i : Fin B.length,
    KPGenuineLeviSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)).topology ε (S i))

local notation "ρS" =>
  let : ∀ i, TopologicalSpace ((G) (B.size i)).Extension := fun i => (D (B.size i)).topology
  (FiniteTensor.external fun i => (τS i).obj.representation).comp
    (FiniteTensor.productSubgroupCoordinates Mᵢ)

local notation "φQ" => fineLeviPowerMap B S K H c m hB

/-- The power tuples whose image in the covered fine Levi is central act on the external tensor
product of the refined Levi representations `τS i` through the character `ω` of the centre of
the ambient cover. This is the hypothesis `hcompat` of
`exists_piRepresentation_equiv_metaplecticTensor_comp`. -/
def RefinedPowerCentralCompatible (ω : Subgroup.center (σ).Extension →* ℂˣ) : Prop :=
  ∀ (q : Q) (hq : φQ q ∈ coveredLeviAmbientCenter C σ)
    (v : PiTensorProduct ℂ fun i => (τS i).obj),
    (ρS) q v = (coveredLeviCenterCharacter C σ ω ⟨φQ q, hq⟩ : ℂ) • v

set_option maxHeartbeats 1600000 in
/-- **Central power tuples act through the ambient central character.** Let the centres of the
block covers act on the refined Levi representations `τS i` through characters `ωS i`, and let
`τC` be a metaplectic tensor product, with central character `ω`, of block representations `X i`
on which the centres act through the same characters `ωS i`. Then every power tuple whose image
in the covered fine Levi is central acts on the external tensor product of the `τS i` through
`ω`. -/
theorem refinedExternal_apply_of_mem_coveredLeviAmbientCenter
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (τS i).obj),
      letI := (D (B.size i)).topology
      (τS i).obj.representation
          ⟨(z : ((G) (B.size i)).Extension), center_le_leviPreimage (S i) _ z.property⟩ v =
        (ωS i z : ℂ) • v)
    (X : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (hX : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (X i).obj),
      letI := (D (B.size i)).topology
      (X i).obj.representation (z : ((G) (B.size i)).Extension) v = (ωS i z : ℂ) • v)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τC : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hτC : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB X ω τC)
    (q : Q) (hq : φQ q ∈ coveredLeviAmbientCenter C σ)
    (v : PiTensorProduct ℂ fun i => (τS i).obj) :
    (ρS) q v = (coveredLeviCenterCharacter C σ ω ⟨φQ q, hq⟩ : ℂ) • v := by
  let instσ : TopologicalSpace (σ).Extension := (D r).topology
  let instD : ∀ i, TopologicalSpace ((G) (B.size i)).Extension :=
    fun i => (D (B.size i)).topology
  let x : ∀ i, ((G) (B.size i)).Extension := q.val.val
  have hxQ : x ∈ blockCoverPowerSubgroup B n κ H c := q.property
  have hxc : (blockCoverLift B κ H c σ m x : (σ).Extension) ∈ Subgroup.center (σ).Extension := by
    rw [← fineLeviPowerMap_apply B S K H c m hB q]
    exact Subgroup.mem_subgroupOf.mp hq
  have hcen : ∀ i, x i ∈ Subgroup.center ((G) (B.size i)).Extension :=
    mem_center_of_blockCoverLift_mem_center B n κ H c σ m hA x hxQ hxc
  let z : ∀ i, Subgroup.center ((G) (B.size i)).Extension := fun i => ⟨x i, hcen i⟩
  have hρ : (ρS) q v = (∏ i, (ωS i (z i) : ℂ)) • v :=
    external_apply_eq_prod_smul _ _ _ (fun i w => hτS i (z i) w) v
  obtain ⟨-, hω, f, x₀, hx₀⟩ := hτC
  let y : ∀ i, powerFactorPreimage B n κ H c i := fun i =>
    ⟨x i, (mem_blockCoverPowerSubgroup_iff B n κ H c x).mp hxQ i⟩
  have h2 := IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f)
    (coveredLeviPowerEquiv B n σ ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y))
    x₀
  rw [coveredLeviBlockPowerTensor_apply B n σ hn (D r) ε κ H c m hA (fun i => D (B.size i)) hB
    X y] at h2
  have hXa : FiniteTensor.external (fun i => (X i).obj.representation)
      (fun i => (y i : ((G) (B.size i)).Extension)) x₀ = (∏ i, (ωS i (z i) : ℂ)) • x₀ :=
    external_apply_eq_prod_smul _ _ _ (fun i w => hX i (z i) w) x₀
  have hres : ∀ (k : coveredLeviPowerSubgroup B n σ) (w : τC.obj),
      ((coveredLeviPowerRestriction B n σ (D r) ε).obj τC).obj.representation k w =
        τC.obj.representation (k : leviPreimage B σ) w := fun _ _ => rfl
  have hyx : (fun i => (y i : ((G) (B.size i)).Extension)) = x := rfl
  have hlift : blockCoverLift B κ H c σ m x =
      ⟨((⟨_, hxc⟩ : Subgroup.center (σ).Extension) : (σ).Extension),
        center_le_leviPreimage B σ hxc⟩ := rfl
  have hk : (coveredLeviPowerEquiv B n σ
      ((localAmbientPowerPresentation B n κ H c σ m hA hB).projection y) : leviPreimage B σ) =
      ⟨((⟨_, hxc⟩ : Subgroup.center (σ).Extension) : (σ).Extension),
        center_le_leviPreimage B σ hxc⟩ :=
    (coveredLeviPowerEquiv_projection B n κ H c σ m hA hB y).trans
      ((congrArg (blockCoverLift B κ H c σ m) hyx).trans hlift)
  have h3 : SmoothRep.hom f ((∏ i, (ωS i (z i) : ℂ)) • x₀) =
      (ω ⟨_, hxc⟩ : ℂ) • SmoothRep.hom f x₀ :=
    (congrArg (SmoothRep.hom f) hXa).symm.trans (h2.trans ((hres _ _).trans
      ((congrArg (fun k => τC.obj.representation k (SmoothRep.hom f x₀)) hk).trans
        (hω _ _))))
  have h4 : (∏ i, (ωS i (z i) : ℂ)) • SmoothRep.hom f x₀ =
      (ω ⟨_, hxc⟩ : ℂ) • SmoothRep.hom f x₀ :=
    (map_smul (SmoothRep.hom f) _ x₀).symm.trans h3
  have hscalar : (∏ i, (ωS i (z i) : ℂ)) = ω ⟨_, hxc⟩ := smul_left_injective ℂ hx₀ h4
  have hzeq : (⟨_, hxc⟩ : Subgroup.center (σ).Extension) =
      coveredLeviAmbientCenterEquiv C σ ⟨φQ q, hq⟩ := by
    apply Subtype.ext
    rw [coe_coveredLeviAmbientCenterEquiv]
    exact (fineLeviPowerMap_apply B S K H c m hB q).symm
  refine hρ.trans ?_
  rw [hscalar, coveredLeviCenterCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← hzeq]

/-- The compatibility `RefinedPowerCentralCompatible` holds when the block central characters
of the `τS i` are those of block representations `X i` of which `τC` is a metaplectic tensor
product with central character `ω`. -/
theorem refinedPowerCentralCompatible_of_isGenuineMetaplecticTensorProduct
    (ωS : ∀ i, Subgroup.center ((G) (B.size i)).Extension →* ℂˣ)
    (hτS : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (τS i).obj),
      letI := (D (B.size i)).topology
      (τS i).obj.representation
          ⟨(z : ((G) (B.size i)).Extension), center_le_leviPreimage (S i) _ z.property⟩ v =
        (ωS i z : ℂ) • v)
    (X : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (hX : ∀ i (z : Subgroup.center ((G) (B.size i)).Extension) (v : (X i).obj),
      letI := (D (B.size i)).topology
      (X i).obj.representation (z : ((G) (B.size i)).Extension) v = (ωS i z : ℂ) • v)
    (ω : Subgroup.center (σ).Extension →* ℂˣ)
    (τC : KPGenuineLeviSmoothRep.{u, u} (σ) (D r).topology ε B)
    (hτC : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB X ω τC) :
    RefinedPowerCentralCompatible B S K H c m hB ε D τS ω :=
  fun q hq v => refinedExternal_apply_of_mem_coveredLeviAmbientCenter B S K H c m hB hn ε D τS
    ωS hτS X hX ω τC hτC q hq v

end Langlands.KazhdanPatterson

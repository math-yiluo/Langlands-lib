import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.SpecialPairRestriction

/-! # The metaplectic tensor product on subgroups of the Levi

Let `Kᵢ` be subgroups of the blocks `GL_{rᵢ}(F)` of a standard Levi, each containing the centre of
its block, for instance the block diagonal subgroups of compositions `γᵢ` of `rᵢ`. The full inverse
images of `∏ᵢ Kᵢ` in the extension of the product of the twisted block cocycles and in the extension
of the block cocycle of the Levi carry special pairs, the restrictions of the special pairs of
`MetaplecticTensorProduct`. The restriction of `powerPreimageEquiv` is an isomorphism between their
first members that matches their parts in the inverse images of the centre. The transfer
`wellMatchedTransfer` along these data takes representations of the first inverse image to
representations of the second; it first extracts the generalized `θ₁`-part, which can be zero.
For the block diagonal subgroups of a refinement `γ` of the block shape, it is the object-level
construction of the transfer of Kaplan–Lapid–Zou (4.6), applied to representations that are
locally `θ₁` on the central elements of the source special pair, with `θ₁` and `θ₂` extending
the source and target central characters, and conditional on the identification of the cocycle
extensions with the covers and of these central elements with the centres. Applied to the tensor
product of genuine representations of the inverse images of the `Kᵢ`, it is likewise the
object-level construction of their metaplectic tensor product (4.8). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uV uW

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] (H : Fˣ →* Fˣ →* A) (c : ℤ)
  {r : ℕ} (B : BlockShape r)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (K : ∀ i : Fin B.length, Subgroup (GeneralLinear (B.size i) F))

/-- The full inverse image of `∏ᵢ Kᵢ` in the extension of the product of the twisted block
cocycles. -/
def productPiPreimage :
    Subgroup (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension :=
  (Subgroup.pi Set.univ K).comap
    (projection (blockInternalCocycle B (twistedBlockCocycle B κ H c)))

/-- The full inverse image of `∏ᵢ Kᵢ` in the extension of the block cocycle of the Levi. -/
def blockPiPreimage : Subgroup (blockLeviCocycle B κ H c).Extension :=
  (Subgroup.pi Set.univ K).comap (projection (blockLeviCocycle B κ H c))

/-- The restriction of `powerPreimageEquiv` to the inverse images of `∏ᵢ Kᵢ`. It goes from the
product side to the side of the block cocycle of the Levi, the direction of the isomorphism
`ι_{γ,β} : H^β_{γ,β} → H_{γ,β}` of Kaplan–Lapid–Zou. -/
def powerPiPreimageEquiv (e : ℕ) (hexp : ∀ a : A, a ^ e = 1) :
    (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K) ≃*
      (blockPowerPreimage H c B κ e).subgroupOf (blockPiPreimage H c B κ K) :=
  subgroupOfMulEquiv (powerPreimageEquiv H c B κ e hexp) fun _ => Iff.rfl

/-- `powerPiPreimageEquiv` matches the two inverse images of the centre. -/
theorem mem_productCenterPreimage_subgroupOf_iff (e : ℕ) (hexp : ∀ a : A, a ^ e = 1)
    (x : (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K)) :
    (x : productPiPreimage H c B κ K) ∈
        (productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K) ↔
      (powerPiPreimageEquiv H c B κ K e hexp x : blockPiPreimage H c B κ K) ∈
        (blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K) :=
  mem_subgroupOf_subgroupOfMulEquiv_iff _ _ (mem_productCenterPreimage_iff H c B κ e hexp) x

omit [Field F] in
/-- The block diagonal subgroup of a block shape contains the centre: scalar matrices are block
scalar matrices. -/
theorem _root_.Langlands.GeneralLinear.BlockShape.center_le_leviSubgroup {F : Type uF} [Field F]
    {m : ℕ} (γ : BlockShape m) : center (GeneralLinear m F) ≤ γ.leviSubgroup F := by
  intro z hz
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, rfl⟩ := hz
  have h : γ.blockScalar F (fun _ => a) = Matrix.GeneralLinearGroup.scalar (Fin m) a := by
    apply Units.ext
    rw [γ.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  rw [← h]
  exact γ.blockScalar_mem_leviSubgroup F _

variable {K} (hK : ∀ i, center (GeneralLinear (B.size i) F) ≤ K i)

include hK in
theorem productCenterPreimage_le_productPiPreimage :
    productCenterPreimage H c B κ ≤ productPiPreimage H c B κ K :=
  fun _ hx i _ => hK i (hx i (Set.mem_univ i))

include hK in
theorem blockCenterPreimage_le_blockPiPreimage :
    blockCenterPreimage H c B κ ≤ blockPiPreimage H c B κ K := by
  intro x hx i _
  have hx' : projection (blockLeviCocycle B κ H c) x ∈
      Subgroup.pi Set.univ fun i => center (GeneralLinear (B.size i) F) := by
    rw [← Subgroup.center_pi]
    exact hx
  exact hK i (hx' i (Set.mem_univ i))

variable (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
  (hhil : ∀ (i : Fin B.length) (x : Fˣ),
    (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ B.size i) → H x y = 1) →
      ∃ z u : Fˣ, x = z ^ B.size i * u ^ e)
  (hB : 0 < B.length)

include hK hτ hskew he hexp hfin hhil hB in
/-- The special-pair assertion of Kaplan–Lapid–Zou, Lemma 4.5 for `β₁ = β` and `β₂ = β`, with
`∏ᵢ Kᵢ` in place of the Levi subgroup of `γ`: in the inverse image of `∏ᵢ Kᵢ` in the extension of
the product of the twisted block cocycles, the inverse images of the blockwise determinant-power
subgroup and of the centre of the Levi form a special pair. Derived from the case `γ = β` by
Kaplan–Lapid–Zou, Lemma 3.9 (8). -/
theorem isSpecialPair_productPiPreimage :
    IsSpecialPair
      ((inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
        (productPiPreimage H c B κ K))
      ((productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K))
      ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K)) :=
  (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB).subgroupOf
    (Or.inr (productCenterPreimage_le_productPiPreimage H c B κ hK))

include hK hτ hskew he hexp hfin hhil in
/-- The special-pair assertion of Kaplan–Lapid–Zou, Lemma 4.5 for `β₁ = β` and `β₂ = (r)`, with
`∏ᵢ Kᵢ` in place of the Levi subgroup of `γ`: in the inverse image of `∏ᵢ Kᵢ` in the extension of
the block cocycle of the Levi, the inverse images of the blockwise determinant-power subgroup and
of the centre of the Levi form a special pair. Derived from the case `γ = β` by
Kaplan–Lapid–Zou, Lemma 3.9 (8). -/
theorem isSpecialPair_blockPiPreimage :
    IsSpecialPair
      ((inl (blockLeviCocycle B κ H c)).range.subgroupOf (blockPiPreimage H c B κ K))
      ((blockPowerPreimage H c B κ e).subgroupOf (blockPiPreimage H c B κ K))
      ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K)) :=
  (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil).subgroupOf
    (Or.inr (blockCenterPreimage_le_blockPiPreimage H c B κ hK))

/-- The coefficients of a central extension lie in the full inverse image of every subgroup of
the base. -/
theorem _root_.Langlands.CentralTwoCocycle.range_inl_le_comap {G : Type*} [Group G]
    (σ : CentralTwoCocycle G A) (M : Subgroup G) : (inl σ).range ≤ M.comap (projection σ) := by
  rintro _ ⟨a, rfl⟩
  change projection σ (inl σ a) ∈ M
  rw [NormalizedTwoCocycle.Extension.projection_inl]
  exact M.one_mem

/-- The coefficients of a central extension that lie in a subgroup `M` of the extension are
central in `M`. -/
theorem _root_.Langlands.CentralTwoCocycle.range_inl_subgroupOf_le_center {G : Type*} [Group G]
    (σ : CentralTwoCocycle G A) (M : Subgroup σ.Extension) :
    (inl σ).range.subgroupOf M ≤ center M := by
  intro x hx
  obtain ⟨a, ha⟩ := mem_subgroupOf.mp hx
  have hc : (x : σ.Extension) ∈ center σ.Extension := ha ▸ CentralTwoCocycle.inl_mem_center _ a
  exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp hc y)

/-- For a cyclic coefficient group, the coefficients in the full inverse image of a subgroup of
the base form a cyclic group. -/
theorem _root_.Langlands.CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap {G : Type*}
    [Group G] [IsCyclic A] (σ : CentralTwoCocycle G A) (M : Subgroup G) :
    IsCyclic ((inl σ).range.subgroupOf (M.comap (projection σ))) :=
  haveI : IsCyclic (inl σ).range :=
    isCyclic_of_surjective (inl σ).rangeRestrict (inl σ).rangeRestrict_surjective
  (Subgroup.subgroupOfEquivOfLe (σ.range_inl_le_comap M)).isCyclic.mpr ‹_›

/-- For a finite coefficient group, the coefficients in the full inverse image of a subgroup of
the base form a finite group. -/
theorem _root_.Langlands.CentralTwoCocycle.finite_range_inl_subgroupOf_comap {G : Type*}
    [Group G] [Finite A] (σ : CentralTwoCocycle G A) (M : Subgroup G) :
    Finite ((inl σ).range.subgroupOf (M.comap (projection σ))) :=
  haveI : Finite (inl σ).range := Finite.of_surjective _ (inl σ).rangeRestrict_surjective
  Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe (σ.range_inl_le_comap M)).symm.toEquiv

section Transfer

variable {L₁ : Subgroup (productPiPreimage H c B κ K)}
  (hL₁ : L₁ ≤ (productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))
  (hLag₁ : IsLagrangian
    (L₁.subgroupOf ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))))
  (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup (blockPiPreimage H c B κ K)}
  (hL₂ : L₂ ≤ (blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))
  (hLag₂ : IsLagrangian
    (L₂.subgroupOf ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))))
  (θ₂ : L₂ →* ℂˣ)
  (hθ : ∀ (x : (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K))
    (hx₁ : (x : productPiPreimage H c B κ K) ∈ L₁)
    (hx₂ : (powerPiPreimageEquiv H c B κ K e hexp x : blockPiPreimage H c B κ K) ∈ L₂),
    θ₂ ⟨_, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The transfer `LI_{θ₂} (LR_{θ₁} π ∘ ι⁻¹)` of a representation `π` of the inverse image of
`∏ᵢ Kᵢ` in the extension of the product of the twisted block cocycles to its inverse image in the
extension of the block cocycle of the Levi, along `ι = powerPiPreimageEquiv`, for Lagrangian
subgroups `L₁`, `L₂` and characters `θ₁`, `θ₂`. It first extracts the generalized `θ₁`-part of
`π`, which can be zero. Here `ι` has the direction of the isomorphism
`ι_{γ,β} : H^β_{γ,β} → H_{γ,β}` of Kaplan–Lapid–Zou, from the product side to the side of the
block cocycle of the Levi, so the transport precomposes with `ι_{γ,β}⁻¹`. For the block diagonal
subgroups `Kᵢ` of a refinement `γ` of the block shape, it is the object-level construction of the
functor of Kaplan–Lapid–Zou (4.6) on representations `π` that are locally `θ₁` on the central
elements of the
source special pair, when `θ₁` and `θ₂` extend the source and target central characters,
conditional on the identification of the cocycle extensions with the covers and of these central
elements with the centres. -/
def leviMetaplecticTransfer (π : Representation ℂ (productPiPreimage H c B κ K) V) :=
  wellMatchedTransfer (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPiPreimageEquiv H c B κ K e hexp)
    (mem_productCenterPreimage_subgroupOf_iff H c B κ K e hexp) hθ π

variable (hAL₂ : (inl (blockLeviCocycle B κ H c)).range.subgroupOf (blockPiPreimage H c B κ K) ≤ L₂)
  (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))

/-- The Lagrangian restriction of the transfer is the Lagrangian restriction of `π` transported
along `powerPiPreimageEquiv` (Kaplan–Lapid–Zou, Proposition 3.19). -/
def lagrangianRestrictionLeviMetaplecticTransferEquiv
    (π : Representation ℂ (productPiPreimage H c B κ K) V) :=
  lagrangianRestrictionWellMatchedTransferEquiv
    (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPiPreimageEquiv H c B κ K e hexp)
    (mem_productCenterPreimage_subgroupOf_iff H c B κ K e hexp) hθ hAL₂ hθ₂ π

include hAL₂ hθ₂ in
/-- For a finite cyclic coefficient group, the transfer is locally `θ₂` on the elements of the
inverse image of the centre that are central in the inverse image of `∏ᵢ Kᵢ`. -/
theorem isLocallyCharacter_leviMetaplecticTransfer [IsCyclic A] [Finite A]
    (π : Representation ℂ (productPiPreimage H c B κ K) V) :
    IsLocallyCharacter
      (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ hθ π)
      ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K) ⊓
        center (blockPiPreimage H c B κ K)).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))) :=
  haveI : IsCyclic ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  isLocallyCharacter_wellMatchedTransfer
    (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPiPreimageEquiv H c B κ K e hexp)
    (mem_productCenterPreimage_subgroupOf_iff H c B κ K e hexp) hθ hAL₂ hθ₂
    (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _) π

/-- Uniqueness, for a finite cyclic coefficient group: a representation of the inverse image of
`∏ᵢ Kᵢ` in the Levi cover that is locally `θ₂` on the central elements of the inverse image of the
centre and whose Lagrangian restriction is that of `π` transported along `powerPiPreimageEquiv` is
isomorphic to the transfer of `π`. -/
def equivLeviMetaplecticTransfer [IsCyclic A] [Finite A]
    (π : Representation ℂ (productPiPreimage H c B κ K) V)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π₂ : Representation ℂ (blockPiPreimage H c B κ K) W)
    (hπ₂ : IsLocallyCharacter π₂
      ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K) ⊓
        center (blockPiPreimage H c B κ K)).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))))
    (hres : (lagrangianRestriction
        (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₂ hLag₂ θ₂
        π₂).Equiv
      (transferRestriction
        (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB) hL₁ hLag₁ θ₁
        (powerPiPreimageEquiv H c B κ K e hexp) π)) :
    π₂.Equiv
      (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ hθ π) :=
  haveI : IsCyclic ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  equivWellMatchedTransfer
    (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPiPreimageEquiv H c B κ K e hexp)
    (mem_productCenterPreimage_subgroupOf_iff H c B κ K e hexp) hθ hAL₂ hθ₂
    (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _) π π₂ hπ₂ hres

variable
  (hAL₁ : (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
    (productPiPreimage H c B κ K) ≤ L₁)
  (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL₁)))

/-- Kaplan–Lapid–Zou, Proposition 3.19, for a finite cyclic coefficient group: if `π` is locally
`θ₁` on the central elements of the source special pair, transferring
`leviMetaplecticTransfer … π` back along `powerPiPreimageEquiv⁻¹` gives a representation isomorphic
to `π`. Here `L₁` and `L₂` contain the coefficients and `θ₁`, `θ₂` are injective on them. -/
def leviMetaplecticTransferSymmEquiv [IsCyclic A] [Finite A]
    (π : Representation ℂ (productPiPreimage H c B κ K) V)
    (hπ : IsLocallyCharacter π
      ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K) ⊓
        center (productPiPreimage H c B κ K)).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :=
  haveI : IsCyclic ((inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
      (productPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap
      (blockInternalCocycle B (twistedBlockCocycle B κ H c)) (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
      (productPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap
      (blockInternalCocycle B (twistedBlockCocycle B κ H c)) (Subgroup.pi Set.univ K)
  wellMatchedTransferSymmEquiv
    (isSpecialPair_productPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPiPreimage H c B κ hK hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPiPreimageEquiv H c B κ K e hexp)
    (mem_productCenterPreimage_subgroupOf_iff H c B κ K e hexp) hθ hAL₁ hθ₁
    (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _) hAL₂ hθ₂ π hπ

end Transfer

section Tensor

variable {Vᵢ : Fin B.length → Type uV} [∀ i, AddCommGroup (Vᵢ i)] [∀ i, Module ℂ (Vᵢ i)]
  (ρ : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Vᵢ i))
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) v,
    ρ i ⟨_, ha⟩ v = (ε.val a : ℂ) • v)

/-- The tensor product of genuine representations of the inverse images of the `Kᵢ` in the twisted
block covers, as a representation of the inverse image of `∏ᵢ Kᵢ` in the extension of the product
of the twisted block cocycles. -/
def blockGenuinePiTensor :
    Representation ℂ (productPiPreimage H c B κ K) (PiTensorProduct ℂ Vᵢ) :=
  centralProductTensorAction _ _
    ((blockInternalCentralProductPresentation B _ hB).restrict
      (fun i => (K i).comap (projection (twistedBlockCocycle B κ H c i)))
      (fun i => CentralTwoCocycle.range_inl_le_comap _ (K i)) (productPiPreimage H c B κ K)
      (blockInternal_image_comap B _ hB K))
    ρ ε fun i a v => hρ i a _ v

/-- The tensor product is genuine: a coefficient acts by `ε`. -/
theorem blockGenuinePiTensor_inl (a : A)
    (ha : inl (blockInternalCocycle B (twistedBlockCocycle B κ H c)) a ∈
      productPiPreimage H c B κ K) (v : PiTensorProduct ℂ Vᵢ) :
    blockGenuinePiTensor H c B κ hB ρ ε hρ ⟨_, ha⟩ v = (ε.val a : ℂ) • v :=
  centralProductTensorAction_coefficient _ _ _ ρ ε _ hB a v

variable {L₁ : Subgroup (productPiPreimage H c B κ K)}
  (hL₁ : L₁ ≤ (productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))
  (hLag₁ : IsLagrangian
    (L₁.subgroupOf ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))))
  (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup (blockPiPreimage H c B κ K)}
  (hL₂ : L₂ ≤ (blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))
  (hLag₂ : IsLagrangian
    (L₂.subgroupOf ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))))
  (θ₂ : L₂ →* ℂˣ)
  (hθ : ∀ (x : (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K))
    (hx₁ : (x : productPiPreimage H c B κ K) ∈ L₁)
    (hx₂ : (powerPiPreimageEquiv H c B κ K e hexp x : blockPiPreimage H c B κ K) ∈ L₂),
    θ₂ ⟨_, hx₂⟩ = θ₁ ⟨x, hx₁⟩)

/-- The transfer of the tensor product of genuine representations `ρᵢ` of the inverse images of
the `Kᵢ` in the twisted block covers to the inverse image of `∏ᵢ Kᵢ` in the Levi cover, for the
Lagrangian subgroups `L₁`, `L₂` and characters `θ₁`, `θ₂`. For the block diagonal subgroups `Kᵢ`
of compositions `γᵢ` of the block sizes, it is the object-level construction of the metaplectic
tensor product of Kaplan–Lapid–Zou (4.8) when `blockGenuinePiTensor` is locally `θ₁` on the
central elements of the source special pair and `θ₁`, `θ₂` extend the source and target central
characters, conditional on the identification of the cocycle extensions with the covers and of
these central elements with the centres; otherwise the generalized `θ₁`-part extracted by
`leviMetaplecticTransfer` can be zero. -/
def leviMetaplecticTensorProduct :=
  leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂
    hθ (blockGenuinePiTensor H c B κ hB ρ ε hρ)

end Tensor

end Langlands.KazhdanPatterson

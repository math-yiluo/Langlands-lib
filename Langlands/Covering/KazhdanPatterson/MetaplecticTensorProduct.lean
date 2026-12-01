import Langlands.Covering.KazhdanPatterson.AmbientPowerLeviTopology
import Langlands.Covering.KazhdanPatterson.BlockPowerCoverEquiv
import Langlands.Covering.KazhdanPatterson.CentralProductSpecialPair
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.GenuinePowerTensor
import Langlands.Covering.KazhdanPatterson.WellMatchedTransfer

/-! # The metaplectic tensor product of Kaplan–Lapid–Zou

The extension of the product `blockInternalCocycle B τ` of the determinant-twisted block cocycles
and the extension of the block cocycle `blockLeviCocycle B κ H c` of the Levi carry well-matched
special pairs: the inverse images of the blockwise determinant-power subgroup and of the centre,
matched by `blockPowerCoverEquiv`. The transfer `wellMatchedTransfer` along them takes
representations of the first extension to representations of the second; it first extracts the
generalized `θ₁`-part, which can be zero. On representations that are locally `θ₁` on the central
elements of the source special pair, with `θ₁`, `θ₂` extending the central characters, it is the
transfer of Kaplan–Lapid–Zou (4.6), and applied to the genuine tensor product of
representations of the block covers it is their metaplectic tensor product (4.8). -/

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

/-- The full inverse image of the blockwise determinant-power subgroup in the extension of the
product of the twisted block cocycles. -/
def productPowerPreimage (e : ℕ) :
    Subgroup (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension :=
  (Subgroup.pi Set.univ fun i => determinantPowerSubgroup e (B.size i) F).comap
    (projection (blockInternalCocycle B (twistedBlockCocycle B κ H c)))

/-- The full inverse image of the centre of the Levi in the extension of the product of the
twisted block cocycles. -/
def productCenterPreimage :
    Subgroup (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension :=
  (Subgroup.pi Set.univ fun i => center (GeneralLinear (B.size i) F)).comap
    (projection (blockInternalCocycle B (twistedBlockCocycle B κ H c)))

/-- `blockPowerCoverEquiv` between the two inverse images of the blockwise determinant-power
subgroup. -/
def powerPreimageEquiv (e : ℕ) (hexp : ∀ a : A, a ^ e = 1) :
    productPowerPreimage H c B κ e ≃* blockPowerPreimage H c B κ e :=
  blockPowerCoverEquiv B e κ H c hexp

/-- `powerPreimageEquiv` matches the two inverse images of the centre. -/
theorem mem_productCenterPreimage_iff (e : ℕ) (hexp : ∀ a : A, a ^ e = 1)
    (x : productPowerPreimage H c B κ e) :
    (x : (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension) ∈
        productCenterPreimage H c B κ ↔
      ((powerPreimageEquiv H c B κ e hexp x : blockPowerPreimage H c B κ e) :
        (blockLeviCocycle B κ H c).Extension) ∈ blockCenterPreimage H c B κ := by
  change _ ∈ Subgroup.pi Set.univ _ ↔
    projection (blockLeviCocycle B κ H c) (blockPowerCoverEquiv B e κ H c hexp x) ∈
      center (B.Levi F)
  exact (SetLike.ext_iff.mp
    (Subgroup.center_pi (G := fun i => GeneralLinear (B.size i) F)) _).symm

variable (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
  (hhil : ∀ (i : Fin B.length) (x : Fˣ),
    (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ B.size i) → H x y = 1) →
      ∃ z u : Fˣ, x = z ^ B.size i * u ^ e)
  (hB : 0 < B.length)

include hτ hskew he hexp hfin hhil hB in
/-- Kaplan–Lapid–Zou, Lemma 4.5 for `γ = β₁ = β`: in the extension of the product of the twisted
block cocycles, the inverse images of the blockwise determinant-power subgroup and of the centre
of the Levi form a special pair. -/
theorem isSpecialPair_productPowerPreimage :
    IsSpecialPair (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range
      (productPowerPreimage H c B κ e) (productCenterPreimage H c B κ) :=
  isSpecialPair_blockInternal B _ hB fun i =>
    isSpecialPair_determinantPowerPreimage H c (twistedBlockCocycle B κ H c i) (hτ i) hskew e he
      hexp hfin (hhil i)

section Transfer

variable
  {L₁ : Subgroup (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension}
  (hL₁ : L₁ ≤ productCenterPreimage H c B κ)
  (hLag₁ : IsLagrangian (L₁.subgroupOf (productCenterPreimage H c B κ))) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup (blockLeviCocycle B κ H c).Extension} (hL₂ : L₂ ≤ blockCenterPreimage H c B κ)
  (hLag₂ : IsLagrangian (L₂.subgroupOf (blockCenterPreimage H c B κ))) (θ₂ : L₂ →* ℂˣ)
  (hθ : ∀ (x : productPowerPreimage H c B κ e)
    (hx₁ : (x : (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension) ∈ L₁)
    (hx₂ : ((powerPreimageEquiv H c B κ e hexp x : blockPowerPreimage H c B κ e) :
      (blockLeviCocycle B κ H c).Extension) ∈ L₂),
    θ₂ ⟨_, hx₂⟩ = θ₁ ⟨x, hx₁⟩)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The transfer `LI_{θ₂} (LR_{θ₁} π ∘ ι⁻¹)` of a representation `π` of the extension of the
product of the twisted block cocycles to the extension of the block cocycle of the Levi, along
`ι = powerPreimageEquiv`, for the Lagrangian subgroups `L₁`, `L₂` and characters `θ₁`, `θ₂`. It
first extracts the generalized `θ₁`-part of `π`, which can be zero. It is the functor of
Kaplan–Lapid–Zou (4.6) for `γ = β` on representations `π` that are locally `θ₁` on the central
elements of `productCenterPreimage`, when `θ₁` and `θ₂` extend the source and target central
characters. -/
def metaplecticTransfer
    (π : Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension V) :=
  wellMatchedTransfer (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPreimageEquiv H c B κ e hexp) (mem_productCenterPreimage_iff H c B κ e hexp)
    hθ π

variable (hAL₂ : (inl (blockLeviCocycle B κ H c)).range ≤ L₂)
  (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))

/-- The Lagrangian restriction of the transfer is the Lagrangian restriction of `π` transported
along `powerPreimageEquiv` (Kaplan–Lapid–Zou, Proposition 3.19). -/
def lagrangianRestrictionMetaplecticTransferEquiv
    (π : Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension V) :=
  lagrangianRestrictionWellMatchedTransferEquiv
    (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPreimageEquiv H c B κ e hexp) (mem_productCenterPreimage_iff H c B κ e hexp)
    hθ hAL₂ hθ₂ π

private theorem isCyclic_range_inl {G : Type*} [Group G] [IsCyclic A]
    (σ : CentralTwoCocycle G A) : IsCyclic (inl σ).range :=
  isCyclic_of_surjective (inl σ).rangeRestrict (inl σ).rangeRestrict_surjective

private theorem finite_range_inl {G : Type*} [Group G] [Finite A] (σ : CentralTwoCocycle G A) :
    Finite (inl σ).range :=
  Finite.of_surjective _ (inl σ).rangeRestrict_surjective

include hAL₂ hθ₂ in
/-- For a finite cyclic coefficient group, the transfer is locally `θ₂` on the elements of the
inverse image of the centre that are central in the Levi cover. -/
theorem isLocallyCharacter_metaplecticTransfer [IsCyclic A] [Finite A]
    (π : Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension V) :
    IsLocallyCharacter
      (metaplecticTransfer H c B κ hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ hθ π)
      (blockCenterPreimage H c B κ ⊓ center (blockLeviCocycle B κ H c).Extension).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))) :=
  haveI := isCyclic_range_inl (blockLeviCocycle B κ H c)
  haveI := finite_range_inl (blockLeviCocycle B κ H c)
  isLocallyCharacter_wellMatchedTransfer
    (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPreimageEquiv H c B κ e hexp) (mem_productCenterPreimage_iff H c B κ e hexp)
    hθ hAL₂ hθ₂ (fun _ ⟨a, ha⟩ => ha ▸ CentralTwoCocycle.inl_mem_center _ a) π

/-- Uniqueness, for a finite cyclic coefficient group: a representation of the Levi cover that is
locally `θ₂` on the central elements of the inverse image of the centre and whose Lagrangian
restriction is that of `π` transported along `powerPreimageEquiv` is isomorphic to the transfer
of `π`. -/
def equivMetaplecticTransfer [IsCyclic A] [Finite A]
    (π : Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension V)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (π₂ : Representation ℂ (blockLeviCocycle B κ H c).Extension W)
    (hπ₂ : IsLocallyCharacter π₂
      (blockCenterPreimage H c B κ ⊓ center (blockLeviCocycle B κ H c).Extension).subtype
      (θ₂.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₂))))
    (hres : (lagrangianRestriction (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp
        hfin hhil) hL₂ hLag₂ θ₂ π₂).Equiv
      (transferRestriction (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin
        hhil hB) hL₁ hLag₁ θ₁ (powerPreimageEquiv H c B κ e hexp) π)) :
    π₂.Equiv
      (metaplecticTransfer H c B κ hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ hθ
        π) :=
  haveI := isCyclic_range_inl (blockLeviCocycle B κ H c)
  haveI := finite_range_inl (blockLeviCocycle B κ H c)
  equivWellMatchedTransfer
    (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPreimageEquiv H c B κ e hexp) (mem_productCenterPreimage_iff H c B κ e hexp)
    hθ hAL₂ hθ₂ (fun _ ⟨a, ha⟩ => ha ▸ CentralTwoCocycle.inl_mem_center _ a) π π₂ hπ₂ hres

variable (hAL₁ : (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range ≤ L₁)
  (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL₁)))

/-- Kaplan–Lapid–Zou, Proposition 3.19, for a finite cyclic coefficient group: if `π` is locally
`θ₁` on the central elements of `productCenterPreimage`, transferring `metaplecticTransfer … π`
back along `powerPreimageEquiv⁻¹` gives a representation isomorphic to `π`. Here `L₁` and `L₂`
contain the coefficients and `θ₁`, `θ₂` are injective on them. -/
def metaplecticTransferSymmEquiv [IsCyclic A] [Finite A]
    (π : Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension V)
    (hπ : IsLocallyCharacter π (productCenterPreimage H c B κ ⊓
        center (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :=
  haveI := isCyclic_range_inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))
  haveI := finite_range_inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))
  wellMatchedTransferSymmEquiv
    (isSpecialPair_productPowerPreimage H c B κ hτ hskew e he hexp hfin hhil hB)
    (isSpecialPair_blockPowerPreimage H c B κ hτ hskew e he hexp hfin hhil) hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ (powerPreimageEquiv H c B κ e hexp) (mem_productCenterPreimage_iff H c B κ e hexp)
    hθ hAL₁ hθ₁ (fun _ ⟨a, ha⟩ => ha ▸ CentralTwoCocycle.inl_mem_center _ a) hAL₂ hθ₂ π hπ

end Transfer

section Tensor

variable {Vᵢ : Fin B.length → Type uV} [∀ i, AddCommGroup (Vᵢ i)] [∀ i, Module ℂ (Vᵢ i)]
  (ρ : ∀ i, Representation ℂ (twistedBlockCocycle B κ H c i).Extension (Vᵢ i))
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a v, ρ i (inl (twistedBlockCocycle B κ H c i) a) v = (ε.val a : ℂ) • v)

/-- The tensor product of genuine representations of the twisted block covers, as a
representation of the extension of the product of the twisted block cocycles. -/
def blockGenuineTensor :
    Representation ℂ (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension
      (PiTensorProduct ℂ Vᵢ) :=
  centralProductTensorAction (fun i => inl (twistedBlockCocycle B κ H c i))
    (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c)))
    (blockInternalCentralProductPresentation B _ hB) ρ ε hρ

/-- The tensor product is genuine: a coefficient acts by `ε`. -/
theorem blockGenuineTensor_inl (a : A) (v : PiTensorProduct ℂ Vᵢ) :
    blockGenuineTensor H c B κ hB ρ ε hρ
        (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c)) a) v = (ε.val a : ℂ) • v :=
  centralProductTensorAction_coefficient _ _ _ ρ ε hρ hB a v

variable {L₁ : Subgroup (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension}
  (hL₁ : L₁ ≤ productCenterPreimage H c B κ)
  (hLag₁ : IsLagrangian (L₁.subgroupOf (productCenterPreimage H c B κ))) (θ₁ : L₁ →* ℂˣ)
  {L₂ : Subgroup (blockLeviCocycle B κ H c).Extension} (hL₂ : L₂ ≤ blockCenterPreimage H c B κ)
  (hLag₂ : IsLagrangian (L₂.subgroupOf (blockCenterPreimage H c B κ))) (θ₂ : L₂ →* ℂˣ)
  (hθ : ∀ (x : productPowerPreimage H c B κ e)
    (hx₁ : (x : (blockInternalCocycle B (twistedBlockCocycle B κ H c)).Extension) ∈ L₁)
    (hx₂ : ((powerPreimageEquiv H c B κ e hexp x : blockPowerPreimage H c B κ e) :
      (blockLeviCocycle B κ H c).Extension) ∈ L₂),
    θ₂ ⟨_, hx₂⟩ = θ₁ ⟨x, hx₁⟩)

/-- The transfer of the tensor product of genuine representations `ρ_i` of the twisted block
covers to the Levi cover, for the Lagrangian subgroups `L₁`, `L₂` and characters `θ₁`, `θ₂`. It
is the metaplectic tensor product of Kaplan–Lapid–Zou (4.8) for `γ = β` when
`blockGenuineTensor` is locally `θ₁` on the central elements of `productCenterPreimage` and `θ₁`,
`θ₂` extend the source and target central characters; otherwise the generalized `θ₁`-part
extracted by `metaplecticTransfer` can be zero. -/
def metaplecticTensorProduct :=
  metaplecticTransfer H c B κ hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ hθ
    (blockGenuineTensor H c B κ hB ρ ε hρ)

end Tensor

end Langlands.KazhdanPatterson

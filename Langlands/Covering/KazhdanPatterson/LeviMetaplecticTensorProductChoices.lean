import Langlands.Covering.KazhdanPatterson.LeviMetaplecticTensorProduct
import Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties
import Langlands.Representation.Tensor.ProductFiltration

/-! # Dependence of the metaplectic tensor product on a subgroup of the Levi on its choices

Properties, on objects, of `leviMetaplecticTransfer` and `leviMetaplecticTensorProduct`:

* they carry isomorphic representations to isomorphic ones, and isomorphisms `ρᵢ ≅ ρᵢ'` of the
  genuine factors induce an isomorphism of the tensor products;
* for a finite cyclic coefficient group, if the Lagrangian subgroups contain the coefficients and
  the Lagrangian characters are injective on them, the transfer of a representation that is
  locally `θ₁` on the central elements of the inverse image of the centre does not depend, up to
  isomorphism, on the Lagrangian subgroups and on the Lagrangian characters with given values on
  the elements that centralize the second members of the special pairs;
* for a finite cyclic coefficient group, if `L₂` contains the coefficients and `θ₂` is injective
  on them, the transfer is compatible with twisting by the pullbacks `ω₁`, `ω₂` of a character
  `ω` of `∏ᵢ Kᵢ`, with the Lagrangian characters twisted by the restrictions of `ω₁`, `ω₂`.

These are object-level consequences, for the special pairs of `LeviMetaplecticTensorProduct`, of
Kaplan–Lapid–Zou, Proposition 3.19 and its proof: their transfer is a functor, does not depend on
the choice of characters, and is compatible with twisting by characters of the base group. The
second item is derived, for the Lagrangian parametrization of `wellMatchedTransfer`, from their
Proposition 3.10 (1) and (3), as in `wellMatchedTransferEquivOfIsLagrangian`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA uG uE uV uW

section CentralProduct

variable {k : ℕ} {A : Type uA} [CommGroup A]
  {G : Fin k → Type uG} [∀ i, Group (G i)] {E : Type uE} [Group E]
  (ι : ∀ i, A →* G i) (j : A →* E) (p : CentralProductPresentation ι j)
  {V : Fin k → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {W : Fin k → Type uW} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {ρ : ∀ i, Representation ℂ (G i) (V i)} {σ : ∀ i, Representation ℂ (G i) (W i)}
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a v, ρ i (ι i a) v = (ε.val a : ℂ) • v)
  (hσ : ∀ i a w, σ i (ι i a) w = (ε.val a : ℂ) • w)

/-- Isomorphisms `ρᵢ ≅ σᵢ` of genuine representations of the factors induce an isomorphism of the
descended tensor products `centralProductTensorAction`. -/
def centralProductTensorActionEquiv (f : ∀ i, (ρ i).Equiv (σ i)) :
    (centralProductTensorAction ι j p ρ ε hρ).Equiv (centralProductTensorAction ι j p σ ε hσ) :=
  Representation.Equiv.mk (FiniteTensorFiltration.externalCongr f).toLinearEquiv fun g => by
    obtain ⟨x, rfl⟩ := p.surjective g
    rw [centralProductTensorAction_projection, centralProductTensorAction_projection]
    exact (FiniteTensorFiltration.externalCongr f).toIntertwiningMap.isIntertwining' x

end CentralProduct

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] (H : Fˣ →* Fˣ →* A) (c : ℤ)
  {r : ℕ} (B : BlockShape r)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  {K : ∀ i : Fin B.length, Subgroup (GeneralLinear (B.size i) F)}

section Tensor

variable (hB : 0 < B.length)
  {Vᵢ : Fin B.length → Type uV} [∀ i, AddCommGroup (Vᵢ i)] [∀ i, Module ℂ (Vᵢ i)]
  {Wᵢ : Fin B.length → Type uW} [∀ i, AddCommGroup (Wᵢ i)] [∀ i, Module ℂ (Wᵢ i)]
  {ρ : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Vᵢ i)}
  {ρ' : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Wᵢ i)}
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) v,
    ρ i ⟨_, ha⟩ v = (ε.val a : ℂ) • v)
  (hρ' : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) w,
    ρ' i ⟨_, ha⟩ w = (ε.val a : ℂ) • w)

/-- Isomorphisms `ρᵢ ≅ ρᵢ'` of genuine representations of the inverse images of the `Kᵢ` induce
an isomorphism of the tensor products `blockGenuinePiTensor`. -/
def blockGenuinePiTensorEquiv (f : ∀ i, (ρ i).Equiv (ρ' i)) :
    (blockGenuinePiTensor H c B κ hB ρ ε hρ).Equiv (blockGenuinePiTensor H c B κ hB ρ' ε hρ') :=
  centralProductTensorActionEquiv _ _ _ ε _ _ f

end Tensor

variable (hK : ∀ i, center (GeneralLinear (B.size i) F) ≤ K i)
  (hτ : ∀ (i : Fin B.length) (t u : Fin (B.size i) → Fˣ),
    twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
  (hhil : ∀ (i : Fin B.length) (x : Fˣ),
    (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ B.size i) → H x y = 1) →
      ∃ z u : Fˣ, x = z ^ B.size i * u ^ e)
  (hB : 0 < B.length)
  {L₁ : Subgroup (productPiPreimage H c B κ K)}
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

section TransferEquiv

variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The transfers `leviMetaplecticTransfer` of isomorphic representations are isomorphic. -/
def leviMetaplecticTransferEquivOfEquiv {π : Representation ℂ (productPiPreimage H c B κ K) V}
    {π' : Representation ℂ (productPiPreimage H c B κ K) W} (f : π.Equiv π') :
    (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂
        hθ π).Equiv
      (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ hθ π') :=
  wellMatchedTransferEquivOfEquiv _ _ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ _ _ hθ f

end TransferEquiv

section TensorEquiv

variable {Vᵢ : Fin B.length → Type uV} [∀ i, AddCommGroup (Vᵢ i)] [∀ i, Module ℂ (Vᵢ i)]
  {Wᵢ : Fin B.length → Type uW} [∀ i, AddCommGroup (Wᵢ i)] [∀ i, Module ℂ (Wᵢ i)]
  {ρ : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Vᵢ i)}
  {ρ' : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Wᵢ i)}
  (ε : FaithfulCoefficientCharacter A)
  (hρ : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) v,
    ρ i ⟨_, ha⟩ v = (ε.val a : ℂ) • v)
  (hρ' : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) w,
    ρ' i ⟨_, ha⟩ w = (ε.val a : ℂ) • w)

/-- Isomorphisms `ρᵢ ≅ ρᵢ'` of genuine representations of the inverse images of the `Kᵢ` induce
an isomorphism of the tensor products `leviMetaplecticTensorProduct`. -/
def leviMetaplecticTensorProductEquivOfEquiv (f : ∀ i, (ρ i).Equiv (ρ' i)) :
    (leviMetaplecticTensorProduct H c B κ hK hτ hskew e he hexp hfin hhil hB ρ ε hρ hL₁ hLag₁ θ₁
        hL₂ hLag₂ θ₂ hθ).Equiv
      (leviMetaplecticTensorProduct H c B κ hK hτ hskew e he hexp hfin hhil hB ρ' ε hρ' hL₁ hLag₁
        θ₁ hL₂ hLag₂ θ₂ hθ) :=
  leviMetaplecticTransferEquivOfEquiv H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂
    hLag₂ θ₂ hθ (blockGenuinePiTensorEquiv H c B κ hB ε hρ hρ' f)

end TensorEquiv

section Independence

variable {L₁' : Subgroup (productPiPreimage H c B κ K)}
  (hL₁' : L₁' ≤ (productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))
  (hLag₁' : IsLagrangian
    (L₁'.subgroupOf ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K))))
  (θ₁' : L₁' →* ℂˣ)
  {L₂' : Subgroup (blockPiPreimage H c B κ K)}
  (hL₂' : L₂' ≤ (blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))
  (hLag₂' : IsLagrangian
    (L₂'.subgroupOf ((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K))))
  (θ₂' : L₂' →* ℂˣ)
  (hθ' : ∀ (x : (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K))
    (hx₁ : (x : productPiPreimage H c B κ K) ∈ L₁')
    (hx₂ : (powerPiPreimageEquiv H c B κ K e hexp x : blockPiPreimage H c B κ K) ∈ L₂'),
    θ₂' ⟨_, hx₂⟩ = θ₁' ⟨x, hx₁⟩)
  (hθθ₁ : ∀ (x : productPiPreimage H c B κ K) (hx : x ∈ L₁) (hx' : x ∈ L₁'),
    x ∈ centralizer
      (((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K) :
        Subgroup (productPiPreimage H c B κ K)) : Set (productPiPreimage H c B κ K)) →
    θ₁' ⟨x, hx'⟩ = θ₁ ⟨x, hx⟩)
  (hθθ₂ : ∀ (x : blockPiPreimage H c B κ K) (hx : x ∈ L₂) (hx' : x ∈ L₂'),
    x ∈ centralizer
      (((blockCenterPreimage H c B κ).subgroupOf (blockPiPreimage H c B κ K) :
        Subgroup (blockPiPreimage H c B κ K)) : Set (blockPiPreimage H c B κ K)) →
    θ₂' ⟨x, hx'⟩ = θ₂ ⟨x, hx⟩)
  (hAL₁ : (inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
    (productPiPreimage H c B κ K) ≤ L₁)
  (hθ₁ : Function.Injective (θ₁.comp (Subgroup.inclusion hAL₁)))
  (hAL₂ : (inl (blockLeviCocycle B κ H c)).range.subgroupOf (blockPiPreimage H c B κ K) ≤ L₂)
  (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Derived from Kaplan–Lapid–Zou, Proposition 3.10 (1) and (3), as in
`wellMatchedTransferEquivOfIsLagrangian`; the analogue, for the Lagrangian parametrization, of the
independence of the choice of characters in the proof of their Proposition 3.19. Let `A` be finite
and cyclic, let `L₁`, `L₂` contain the coefficients in the two inverse images of `∏ᵢ Kᵢ` with
`θ₁`, `θ₂` injective on them, and let `θ₁'`, `θ₂'` be characters of other Lagrangian subgroups
`L₁'`, `L₂'` that correspond under `powerPiPreimageEquiv` and agree with `θ₁`, `θ₂` on the
elements that centralize the second members. Then the transfers of a representation `π` that is
locally `θ₁` on the central elements of the inverse image of the centre along `(θ₁', θ₂')` and
along `(θ₁, θ₂)` are isomorphic. -/
def leviMetaplecticTransferEquivOfIsLagrangian [IsCyclic A] [Finite A]
    (π : Representation ℂ (productPiPreimage H c B κ K) V)
    (hπ : IsLocallyCharacter π
      ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K) ⊓
        center (productPiPreimage H c B κ K)).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :
    (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁' hLag₁' θ₁' hL₂'
        hLag₂' θ₂' hθ' π).Equiv
      (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂ hLag₂
        θ₂ hθ π) :=
  haveI : IsCyclic ((inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
      (productPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap
      (blockInternalCocycle B (twistedBlockCocycle B κ H c)) (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockInternalCocycle B (twistedBlockCocycle B κ H c))).range.subgroupOf
      (productPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap
      (blockInternalCocycle B (twistedBlockCocycle B κ H c)) (Subgroup.pi Set.univ K)
  haveI : IsCyclic ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  wellMatchedTransferEquivOfIsLagrangian _ _ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ _ _ hθ hL₁' hLag₁' θ₁' hL₂'
    hLag₂' θ₂' hθ' hθθ₁ hθθ₂ hAL₁ hθ₁ (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _) hAL₂
    hθ₂ (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _) π hπ

/-- The case of `leviMetaplecticTensorProduct`: for a finite cyclic coefficient group, under the
hypotheses of `leviMetaplecticTransferEquivOfIsLagrangian`, if `blockGenuinePiTensor` is locally
`θ₁` on the central elements of the inverse image of the centre, the tensor product does not
depend, up to isomorphism, on the Lagrangian subgroups and on the characters with given values on
the elements centralizing the second members. -/
def leviMetaplecticTensorProductEquivOfIsLagrangian [IsCyclic A] [Finite A]
    {Vᵢ : Fin B.length → Type uV} [∀ i, AddCommGroup (Vᵢ i)] [∀ i, Module ℂ (Vᵢ i)]
    (ρ : ∀ i, Representation ℂ ((K i).comap (projection (twistedBlockCocycle B κ H c i))) (Vᵢ i))
    (ε : FaithfulCoefficientCharacter A)
    (hρ : ∀ i a (ha : inl (twistedBlockCocycle B κ H c i) a ∈
      (K i).comap (projection (twistedBlockCocycle B κ H c i))) v,
      ρ i ⟨_, ha⟩ v = (ε.val a : ℂ) • v)
    (hπ : IsLocallyCharacter (blockGenuinePiTensor H c B κ hB ρ ε hρ)
      ((productCenterPreimage H c B κ).subgroupOf (productPiPreimage H c B κ K) ⊓
        center (productPiPreimage H c B κ K)).subtype
      (θ₁.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag₁)))) :
    (leviMetaplecticTensorProduct H c B κ hK hτ hskew e he hexp hfin hhil hB ρ ε hρ hL₁' hLag₁'
        θ₁' hL₂' hLag₂' θ₂' hθ').Equiv
      (leviMetaplecticTensorProduct H c B κ hK hτ hskew e he hexp hfin hhil hB ρ ε hρ hL₁ hLag₁
        θ₁ hL₂ hLag₂ θ₂ hθ) :=
  leviMetaplecticTransferEquivOfIsLagrangian H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁
    θ₁ hL₂ hLag₂ θ₂ hθ hL₁' hLag₁' θ₁' hL₂' hLag₂' θ₂' hθ' hθθ₁ hθθ₂ hAL₁ hθ₁ hAL₂ hθ₂ _ hπ

end Independence

section Twist

/-- The pullback of a character `ω` of `∏ᵢ Kᵢ` to its inverse image in the extension of the
product of the twisted block cocycles. -/
def productPiPreimageCharacter (ω : Subgroup.pi Set.univ K →* ℂˣ) :
    productPiPreimage H c B κ K →* ℂˣ :=
  ω.comp ((projection (blockInternalCocycle B (twistedBlockCocycle B κ H c))).subgroupComap
    (Subgroup.pi Set.univ K))

/-- The pullback of a character `ω` of `∏ᵢ Kᵢ` to its inverse image in the extension of the block
cocycle of the Levi. -/
def blockPiPreimageCharacter (ω : Subgroup.pi Set.univ K →* ℂˣ) :
    blockPiPreimage H c B κ K →* ℂˣ :=
  ω.comp ((projection (blockLeviCocycle B κ H c)).subgroupComap (Subgroup.pi Set.univ K))

/-- The two pullbacks of a character of `∏ᵢ Kᵢ` correspond under `powerPiPreimageEquiv`, which
lies over the identity of the Levi. -/
theorem blockPiPreimageCharacter_powerPiPreimageEquiv (ω : Subgroup.pi Set.univ K →* ℂˣ)
    (x : (productPowerPreimage H c B κ e).subgroupOf (productPiPreimage H c B κ K)) :
    blockPiPreimageCharacter H c B κ ω
        (powerPiPreimageEquiv H c B κ K e hexp x : blockPiPreimage H c B κ K) =
      productPiPreimageCharacter H c B κ ω (x : productPiPreimage H c B κ K) :=
  rfl

/-- The pullback of a character of `∏ᵢ Kᵢ` is trivial on the coefficients. -/
theorem blockPiPreimageCharacter_eq_one (ω : Subgroup.pi Set.univ K →* ℂˣ)
    (x : blockPiPreimage H c B κ K)
    (hx : x ∈ (inl (blockLeviCocycle B κ H c)).range.subgroupOf (blockPiPreimage H c B κ K)) :
    blockPiPreimageCharacter H c B κ ω x = 1 := by
  obtain ⟨a, ha⟩ := mem_subgroupOf.mp hx
  have h1 : (projection (blockLeviCocycle B κ H c)).subgroupComap (Subgroup.pi Set.univ K) x =
      1 := by
    apply Subtype.ext
    change projection (blockLeviCocycle B κ H c) (x : (blockLeviCocycle B κ H c).Extension) = 1
    rw [← ha, NormalizedTwoCocycle.Extension.projection_inl]
  exact (congrArg ω h1).trans (map_one ω)

variable (hAL₂ : (inl (blockLeviCocycle B κ H c)).range.subgroupOf (blockPiPreimage H c B κ K) ≤ L₂)
  (hθ₂ : Function.Injective (θ₂.comp (Subgroup.inclusion hAL₂)))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- An object-level form of Kaplan–Lapid–Zou, Proposition 3.19, compatibility with twisting by a
character `ω` of the base group `∏ᵢ Kᵢ`, with `ω₁`, `ω₂` its pullbacks to the two inverse images.
Let `A` be finite and cyclic, and let `L₂` contain the coefficients in the inverse image in the
extension of the block cocycle of the Levi, with `θ₂` injective on them. Then for every
representation `π`, the transfer of `π ω₁` along the characters `θ₁ ω₁|_{L₁}`, `θ₂ ω₂|_{L₂}` is
isomorphic to the twist by `ω₂` of the transfer of `π`. -/
def leviMetaplecticTransferTwistEquiv [IsCyclic A] [Finite A]
    (ω : Subgroup.pi Set.univ K →* ℂˣ) (π : Representation ℂ (productPiPreimage H c B κ K) V) :
    (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁
        (θ₁ * (productPiPreimageCharacter H c B κ ω).comp L₁.subtype) hL₂ hLag₂
        (θ₂ * (blockPiPreimageCharacter H c B κ ω).comp L₂.subtype)
        (twist_congruous θ₁ θ₂ (powerPiPreimageEquiv H c B κ K e hexp) hθ
          (productPiPreimageCharacter H c B κ ω) (blockPiPreimageCharacter H c B κ ω)
          (blockPiPreimageCharacter_powerPiPreimageEquiv H c B κ e hexp ω))
        (twist (productPiPreimageCharacter H c B κ ω) π)).Equiv
      (twist (blockPiPreimageCharacter H c B κ ω)
        (leviMetaplecticTransfer H c B κ hK hτ hskew e he hexp hfin hhil hB hL₁ hLag₁ θ₁ hL₂
          hLag₂ θ₂ hθ π)) :=
  haveI : IsCyclic ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.isCyclic_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  haveI : Finite ((inl (blockLeviCocycle B κ H c)).range.subgroupOf
      (blockPiPreimage H c B κ K)) :=
    CentralTwoCocycle.finite_range_inl_subgroupOf_comap (blockLeviCocycle B κ H c)
      (Subgroup.pi Set.univ K)
  wellMatchedTransferTwistEquiv _ _ hL₁ hLag₁ θ₁ hL₂ hLag₂ θ₂ _ _ hθ _ _
    (blockPiPreimageCharacter_powerPiPreimageEquiv H c B κ e hexp ω) hAL₂ hθ₂
    (CentralTwoCocycle.range_inl_subgroupOf_le_center _ _)
    (blockPiPreimageCharacter_eq_one H c B κ ω) π

end Twist

end Langlands.KazhdanPatterson

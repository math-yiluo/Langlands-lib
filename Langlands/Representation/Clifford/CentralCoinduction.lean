import Langlands.Representation.Clifford.CoinductionDescent
import Langlands.Representation.Clifford.CoinductionIsotypic
import Langlands.Representation.Clifford.RestrictionHomCount
import Langlands.Representation.Filtration.RepresentationLength

/-! # Coinduction through a central character

Let `φ : Q → L` be a group homomorphism, `Z` a central subgroup of `L` and `ω` a character of
`Z`, and write `K = Z ⊔ φ(Q)`. A representation `ρ` of `Q` on which `ker φ` acts trivially and
`φ⁻¹(Z)` acts through `ω ∘ φ` descends to `φ(Q)` and extends to `K`, with `Z` acting through
`ω`; coinducing the extension gives a representation of `L`.

* `repLength_piRepresentation`: the length of a finite product of representations is the sum of
  the lengths.
* `centralExtension`, `centralCoind`: the extension to `K` and its coinduction to `L`;
  `mem_centralCoind_iff` describes the coinduced functions through `Z` and `Q`.
* `centralCoindMap`, `centralCoindEquiv`, `centralCoindPiEquiv`: functoriality and
  compatibility with finite products.
* `repLength_centralCoind_eq_add`: for normal `K`, the construction is exact, so lengths add up
  along short exact sequences.
* `nonempty_coind_restriction_equiv_pi`: if `K` is normal of finite index containing every
  commutator, a representation `τ` of `L` isomorphic to its twists by the characters trivial on
  `K` has coinduction of its restriction to `K` isomorphic to `[L : K]` copies of `τ`.
* `nonempty_centralCoind_comp_equiv_pi`: the same for the central coinduction of the pullback
  along `φ` of a representation of `L` on which `Z` acts through `ω`.
-/

noncomputable section

namespace Langlands.Clifford

open Representation

universe uG uL uQ uV uW uX

section PiLength

variable {G : Type uG} [Group G] {ι : Type*} [Fintype ι] {V : ι → Type uV}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The length of a finite product of representations is the sum of their lengths. -/
theorem repLength_piRepresentation (ρ : ∀ i, Representation ℂ G (V i)) :
    repLength (piRepresentation ρ) = ∑ i, repLength (ρ i) := by
  unfold repLength
  rw [(piAsModuleEquiv ρ).length_eq, Module.length_pi_of_fintype]

/-- The length of `n` copies of a representation is `n` times its length. -/
theorem repLength_piRepresentation_const {W : Type uW} [AddCommGroup W] [Module ℂ W] (n : ℕ)
    (σ : Representation ℂ G W) :
    repLength (piRepresentation fun _ : Fin n => σ) = n * repLength σ := by
  rw [repLength_piRepresentation, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

end PiLength

/-- The space of a coinduced complex representation is an additive group. Instance search does
not find this structure by itself. -/
local instance coindVAddCommGroupOfHom {K : Type*} [Group K] {L : Type*} [Group L] (ψ : K →* L)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (U : Representation ℂ K W) :
    AddCommGroup (coindV ψ U) :=
  Submodule.addCommGroup _

section CentralCoinduction

variable {L : Type uL} [Group L] (Z : Subgroup L) {Q : Type uQ} [Group Q] (φ : Q →* L)
  (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A representation of `Q` is compatible with `φ` and `ω` when the kernel of `φ` acts trivially
and every element mapped into `Z` acts through `ω`. -/
structure CentralDescentCompatible (ρ : Representation ℂ Q V) : Prop where
  ker_le : φ.ker ≤ ρ.asGroupHom.ker
  compat : ∀ (q : Q) (hq : φ q ∈ Z) (v : V), ρ q v = (ω ⟨φ q, hq⟩ : ℂ) • v

include hZ in
/-- A central subgroup centralizes the image of `φ`. -/
theorem le_centralizer_range_of_le_center :
    Z ≤ Subgroup.centralizer (φ.range : Set L) :=
  fun _ hz h _ => Subgroup.mem_center_iff.mp (hZ hz) h

variable {Z φ ω} in
/-- A compatible representation descends to the image of `φ` compatibly with `ω`. -/
theorem CentralDescentCompatible.descend_compatible {ρ : Representation ℂ Q V}
    (h : CentralDescentCompatible Z φ ω ρ) :
    KazhdanPatterson.CentralCharacterCompatible Z φ.range ω
      (descendRepresentation φ.rangeRestrict φ.rangeRestrict_surjective ρ
        (by rw [MonoidHom.ker_rangeRestrict]; exact h.ker_le)) := by
  intro z hz v
  obtain ⟨q, hq⟩ := hz
  have hqZ : φ q ∈ Z := hq ▸ z.property
  have h1 : (⟨(z : L), ⟨q, hq⟩⟩ : φ.range) = φ.rangeRestrict q := Subtype.ext hq.symm
  have h2 : (⟨φ q, hqZ⟩ : Z) = z := Subtype.ext hq
  rw [h1, descendRepresentation_apply, h.compat q hqZ, h2]

/-- The extension of a compatible representation of `Q` to `Z ⊔ φ(Q)`, with `Z` acting through
`ω` and `φ(q)` acting as `q`. -/
def centralExtension (ρ : Representation ℂ Q V) (h : CentralDescentCompatible Z φ ω ρ) :
    Representation ℂ ↥(Z ⊔ φ.range) V :=
  KazhdanPatterson.centralCharacterExtension Z φ.range
    (le_centralizer_range_of_le_center Z φ hZ) ω
    (descendRepresentation φ.rangeRestrict φ.rangeRestrict_surjective ρ
      (by rw [MonoidHom.ker_rangeRestrict]; exact h.ker_le)) h.descend_compatible

/-- The extension at a product `z φ(q)`. -/
theorem centralExtension_mk (ρ : Representation ℂ Q V) (h : CentralDescentCompatible Z φ ω ρ)
    (z : Z) (q : Q) (v : V) :
    centralExtension Z φ hZ ω ρ h
      (KazhdanPatterson.commutingProductHom Z φ.range
        (le_centralizer_range_of_le_center Z φ hZ) (z, φ.rangeRestrict q)) v =
      (ω z : ℂ) • ρ q v := by
  rw [centralExtension, KazhdanPatterson.centralCharacterExtension_product,
    descendRepresentation_apply]

/-- Every element of `Z ⊔ φ(Q)` is a product `z φ(q)`. -/
theorem exists_eq_commutingProductHom (k : ↥(Z ⊔ φ.range)) :
    ∃ (z : Z) (q : Q), k = KazhdanPatterson.commutingProductHom Z φ.range
      (le_centralizer_range_of_le_center Z φ hZ) (z, φ.rangeRestrict q) := by
  obtain ⟨⟨z, ⟨x, q, rfl⟩⟩, rfl⟩ := KazhdanPatterson.commutingProductHom_surjective Z φ.range
    (le_centralizer_range_of_le_center Z φ hZ) k
  exact ⟨z, q, rfl⟩

/-- The coinduction to `L` of the extension of a compatible representation to `Z ⊔ φ(Q)`. -/
abbrev centralCoind (ρ : Representation ℂ Q V) (h : CentralDescentCompatible Z φ ω ρ) :
    Representation ℂ L (coindV (Z ⊔ φ.range).subtype (centralExtension Z φ hZ ω ρ h)) :=
  (centralExtension Z φ hZ ω ρ h).coind (Z ⊔ φ.range).subtype

/-- The coinduced functions are the functions `f : L → V` with
`f (z φ(q) y) = ω(z) ρ(q) f(y)`. -/
theorem mem_centralCoind_iff (ρ : Representation ℂ Q V) (h : CentralDescentCompatible Z φ ω ρ)
    (f : L → V) :
    f ∈ coindV (Z ⊔ φ.range).subtype (centralExtension Z φ hZ ω ρ h) ↔
      ∀ (z : Z) (q : Q) (y : L), f ((z : L) * φ q * y) = (ω z : ℂ) • ρ q (f y) := by
  rw [mem_coindV]
  constructor
  · intro hf z q y
    have h1 := hf (KazhdanPatterson.commutingProductHom Z φ.range
      (le_centralizer_range_of_le_center Z φ hZ) (z, φ.rangeRestrict q)) y
    rw [centralExtension_mk] at h1
    exact h1
  · intro hf k y
    obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
    rw [centralExtension_mk]
    exact hf z q y

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- An intertwiner of compatible representations intertwines their extensions. -/
def centralExtensionMap {ρ : Representation ℂ Q V} {σ : Representation ℂ Q W}
    (hρ : CentralDescentCompatible Z φ ω ρ) (hσ : CentralDescentCompatible Z φ ω σ)
    (f : ρ.IntertwiningMap σ) :
    (centralExtension Z φ hZ ω ρ hρ).IntertwiningMap (centralExtension Z φ hZ ω σ hσ) where
  toLinearMap := f.toLinearMap
  isIntertwining' k := by
    obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
    refine LinearMap.ext fun v => ?_
    change f (centralExtension Z φ hZ ω ρ hρ _ v) = centralExtension Z φ hZ ω σ hσ _ (f v)
    rw [centralExtension_mk, centralExtension_mk, map_smul, IntertwiningMap.isIntertwining]

/-- The coinduction of an intertwiner. -/
def centralCoindMap {ρ : Representation ℂ Q V} {σ : Representation ℂ Q W}
    (hρ : CentralDescentCompatible Z φ ω ρ) (hσ : CentralDescentCompatible Z φ ω σ)
    (f : ρ.IntertwiningMap σ) :
    (centralCoind Z φ hZ ω ρ hρ).IntertwiningMap (centralCoind Z φ hZ ω σ hσ) :=
  coindMap (Z ⊔ φ.range).subtype (centralExtensionMap Z φ hZ ω hρ hσ f)

theorem centralCoindMap_apply {ρ : Representation ℂ Q V} {σ : Representation ℂ Q W}
    (hρ : CentralDescentCompatible Z φ ω ρ) (hσ : CentralDescentCompatible Z φ ω σ)
    (f : ρ.IntertwiningMap σ) (x : coindV (Z ⊔ φ.range).subtype (centralExtension Z φ hZ ω ρ hρ))
    (y : L) : (centralCoindMap Z φ hZ ω hρ hσ f x).1 y = f (x.1 y) := rfl

/-- Equivalent compatible representations have equivalent coinductions. -/
def centralCoindEquiv {ρ : Representation ℂ Q V} {σ : Representation ℂ Q W}
    (hρ : CentralDescentCompatible Z φ ω ρ) (hσ : CentralDescentCompatible Z φ ω σ)
    (e : ρ.Equiv σ) :
    (centralCoind Z φ hZ ω ρ hρ).Equiv (centralCoind Z φ hZ ω σ hσ) :=
  Representation.Equiv.mk
    { toFun := centralCoindMap Z φ hZ ω hρ hσ e.toIntertwiningMap
      invFun := centralCoindMap Z φ hZ ω hσ hρ e.symm.toIntertwiningMap
      map_add' := (centralCoindMap Z φ hZ ω hρ hσ e.toIntertwiningMap).toLinearMap.map_add
      map_smul' := (centralCoindMap Z φ hZ ω hρ hσ e.toIntertwiningMap).toLinearMap.map_smul
      left_inv := fun x => Subtype.ext (funext fun y => e.symm_apply_apply (x.1 y))
      right_inv := fun x => Subtype.ext (funext fun y => e.apply_symm_apply (x.1 y)) }
    fun g => (centralCoindMap Z φ hZ ω hρ hσ e.toIntertwiningMap).isIntertwining' g

section Pi

variable {ι : Type*} {Vι : ι → Type uV} [∀ i, AddCommGroup (Vι i)] [∀ i, Module ℂ (Vι i)]
  (ρs : ∀ i, Representation ℂ Q (Vι i))

variable {Z φ ω} in
/-- A product of compatible representations is compatible. -/
theorem CentralDescentCompatible.pi (hρs : ∀ i, CentralDescentCompatible Z φ ω (ρs i)) :
    CentralDescentCompatible Z φ ω (piRepresentation ρs) where
  ker_le q hq := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [Representation.asGroupHom_apply, Units.val_one]
    refine LinearMap.ext fun v => funext fun i => ?_
    have h := (hρs i).ker_le hq
    rw [MonoidHom.mem_ker] at h
    have h' := congrArg (fun u : (Vι i →ₗ[ℂ] Vι i)ˣ => (u : Vι i →ₗ[ℂ] Vι i) (v i)) h
    simp only [Representation.asGroupHom_apply, Units.val_one, Module.End.one_apply] at h'
    exact h'
  compat q hq v := funext fun i => (hρs i).compat q hq (v i)

/-- The coinduction of a product is the product of the coinductions. -/
def centralCoindPiEquiv (hρs : ∀ i, CentralDescentCompatible Z φ ω (ρs i)) :
    (centralCoind Z φ hZ ω (piRepresentation ρs) (CentralDescentCompatible.pi ρs hρs)).Equiv
      (piRepresentation fun i => centralCoind Z φ hZ ω (ρs i) (hρs i)) :=
  Representation.Equiv.mk
    { toFun := fun f i => ⟨fun y => f.1 y i, (mem_centralCoind_iff Z φ hZ ω (ρs i) (hρs i) _).mpr
          fun z q y => congrFun ((mem_centralCoind_iff Z φ hZ ω _ _ _).mp f.2 z q y) i⟩
      invFun := fun g => ⟨fun y i => (g i).1 y,
        (mem_centralCoind_iff Z φ hZ ω _ _ _).mpr fun z q y => funext fun i =>
          (mem_centralCoind_iff Z φ hZ ω (ρs i) (hρs i) _).mp (g i).2 z q y⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    fun _ => LinearMap.ext fun _ => rfl

end Pi

section Exact

variable {X : Type uX} [AddCommGroup X] [Module ℂ X]
  {ρ₁ : Representation ℂ Q V} {ρ₂ : Representation ℂ Q W} {ρ₃ : Representation ℂ Q X}
  (h₁ : CentralDescentCompatible Z φ ω ρ₁) (h₂ : CentralDescentCompatible Z φ ω ρ₂)
  (h₃ : CentralDescentCompatible Z φ ω ρ₃)
  (f : ρ₁.IntertwiningMap ρ₂) (g : ρ₂.IntertwiningMap ρ₃)

/-- The coinduction of an injective intertwiner is injective. -/
theorem centralCoindMap_injective (hf : Function.Injective f) :
    Function.Injective (centralCoindMap Z φ hZ ω h₁ h₂ f) :=
  fun _ _ hab => Subtype.ext (funext fun y => hf (congrFun (congrArg Subtype.val hab) y))

/-- Coinduction carries an exact pair `f`, `g` with injective `f` to an exact pair. -/
theorem range_centralCoindMap_eq_ker (hf : Function.Injective f)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    LinearMap.range (centralCoindMap Z φ hZ ω h₁ h₂ f).toLinearMap =
      LinearMap.ker (centralCoindMap Z φ hZ ω h₂ h₃ g).toLinearMap := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    refine Subtype.ext (funext fun y => ?_)
    have hy : f (a.1 y) ∈ LinearMap.ker g.toLinearMap := hfg ▸ ⟨a.1 y, rfl⟩
    exact hy
  · intro hx
    rw [LinearMap.mem_ker] at hx
    have hmem : ∀ y, x.1 y ∈ LinearMap.range f.toLinearMap := fun y => by
      rw [hfg, LinearMap.mem_ker]
      exact congrFun (congrArg Subtype.val hx) y
    choose a ha using hmem
    have ha' : a ∈ coindV (Z ⊔ φ.range).subtype (centralExtension Z φ hZ ω ρ₁ h₁) := by
      rw [mem_centralCoind_iff]
      intro z q y
      apply hf
      change f.toLinearMap (a _) = f.toLinearMap ((ω z : ℂ) • ρ₁ q (a y))
      rw [ha, map_smul, IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining,
        ← IntertwiningMap.toLinearMap_apply, ha]
      exact (mem_centralCoind_iff Z φ hZ ω ρ₂ h₂ _).mp x.2 z q y
    exact ⟨⟨a, ha'⟩, Subtype.ext (funext fun y => ha y)⟩

/-- For normal `Z ⊔ φ(Q)`, the coinduction of a surjective intertwiner is surjective: a
preimage is built from a preimage of the values at chosen coset representatives. -/
theorem centralCoindMap_surjective [(Z ⊔ φ.range).Normal] (hg : Function.Surjective g) :
    Function.Surjective (centralCoindMap Z φ hZ ω h₂ h₃ g) := by
  classical
  intro x
  let K := Z ⊔ φ.range
  let r : L → L := fun y => (QuotientGroup.mk y : L ⧸ K).out
  have hr : ∀ y, y * (r y)⁻¹ ∈ K := fun y => by
    have h1 : y⁻¹ * r y ∈ K := QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk y)).symm
    have h2 := Subgroup.Normal.conj_mem ‹K.Normal› _ (K.inv_mem h1) y
    simpa [mul_assoc] using h2
  have hrk : ∀ (k : K) (y : L), r ((k : L) * y) = r y := fun k y => by
    change (QuotientGroup.mk _ : L ⧸ K).out = (QuotientGroup.mk _ : L ⧸ K).out
    congr 1
    refine QuotientGroup.eq.mpr ?_
    have h1 := Subgroup.Normal.conj_mem ‹K.Normal› _ (K.inv_mem k.2) y⁻¹
    simpa [mul_assoc] using h1
  let s : X → W := Function.surjInv hg
  let U₂ := centralExtension Z φ hZ ω ρ₂ h₂
  let U₃ := centralExtension Z φ hZ ω ρ₃ h₃
  let a : L → W := fun y => U₂ ⟨y * (r y)⁻¹, hr y⟩ (s (x.1 (r y)))
  have ha : a ∈ coindV K.subtype U₂ := by
    rw [mem_coindV]
    intro k y
    have e1 : (⟨(k : L) * y * (r ((k : L) * y))⁻¹, hr _⟩ : K) = k * ⟨y * (r y)⁻¹, hr y⟩ :=
      Subtype.ext (by
        change (k : L) * y * (r ((k : L) * y))⁻¹ = (k : L) * (y * (r y)⁻¹)
        rw [hrk k y, mul_assoc])
    change U₂ ⟨(k : L) * y * (r ((k : L) * y))⁻¹, hr _⟩ (s (x.1 (r ((k : L) * y)))) =
      U₂ k (U₂ ⟨y * (r y)⁻¹, hr y⟩ (s (x.1 (r y))))
    rw [e1, hrk k y, map_mul, Module.End.mul_apply]
  refine ⟨⟨a, ha⟩, Subtype.ext (funext fun y => ?_)⟩
  change g (U₂ ⟨y * (r y)⁻¹, hr y⟩ (s (x.1 (r y)))) = x.1 y
  have hint := IntertwiningMap.isIntertwining _ _ (centralExtensionMap Z φ hZ ω h₂ h₃ g)
    (⟨y * (r y)⁻¹, hr y⟩ : K) (s (x.1 (r y)))
  change g (U₂ _ _) = U₃ _ (g (s (x.1 (r y)))) at hint
  rw [hint, Function.surjInv_eq hg]
  have hx := (mem_coindV _ _ _).mp x.2 ⟨y * (r y)⁻¹, hr y⟩ (r y)
  change x.1 (y * (r y)⁻¹ * r y) = U₃ _ (x.1 (r y)) at hx
  rw [← hx, inv_mul_cancel_right]

/-- **Exactness.** For normal `Z ⊔ φ(Q)`, the lengths of the coinductions add up along a short
exact sequence of compatible representations. -/
theorem repLength_centralCoind_eq_add [(Z ⊔ φ.range).Normal] (hf : Function.Injective f)
    (hg : Function.Surjective g)
    (hfg : LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap) :
    repLength (centralCoind Z φ hZ ω ρ₂ h₂) =
      repLength (centralCoind Z φ hZ ω ρ₁ h₁) + repLength (centralCoind Z φ hZ ω ρ₃ h₃) :=
  repLength_eq_add_of_exact (centralCoindMap Z φ hZ ω h₁ h₂ f) (centralCoindMap Z φ hZ ω h₂ h₃ g)
    (centralCoindMap_injective Z φ hZ ω h₁ h₂ f hf)
    (centralCoindMap_surjective Z φ hZ ω h₂ h₃ g hg)
    (range_centralCoindMap_eq_ker Z φ hZ ω h₁ h₂ h₃ f g hf hfg)

end Exact

end CentralCoinduction

section Restriction

variable {L : Type uL} [Group L] (K : Subgroup L) [K.Normal] {X : Type uX} [AddCommGroup X]
  [Module ℂ X] (τ : Representation ℂ L X)

/-- For `f` in the coinduction of the restriction of `τ` to a normal subgroup `K`, the vector
`τ y⁻¹ (f y)` depends only on the coset `y K`; here it is computed at the chosen representative. -/
theorem coind_restriction_apply_out (f : coindV K.subtype (τ.comp K.subtype)) (y : L) :
    τ (QuotientGroup.mk (s := K) y).out⁻¹ (f.1 (QuotientGroup.mk (s := K) y).out) =
      τ y⁻¹ (f.1 y) := by
  set o := (QuotientGroup.mk (s := K) y : L ⧸ K).out with ho
  have hmk : (QuotientGroup.mk o : L ⧸ K) = QuotientGroup.mk y := QuotientGroup.out_eq' _
  have hk : o * y⁻¹ ∈ K := by
    have h1 : o⁻¹ * y ∈ K := QuotientGroup.eq.mp hmk
    have h2 := Subgroup.Normal.conj_mem ‹K.Normal› _ h1 o
    have h3 : y * o⁻¹ ∈ K := by simpa [mul_assoc] using h2
    simpa using K.inv_mem h3
  have hf := (mem_coindV _ _ _).mp f.2 ⟨o * y⁻¹, hk⟩ y
  change f.1 (o * y⁻¹ * y) = τ (o * y⁻¹) (f.1 y) at hf
  rw [inv_mul_cancel_right] at hf
  rw [hf, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left]

variable [K.FiniteIndex]

/-- Let `K` be a normal subgroup of finite index containing every commutator, and let `τ` be
isomorphic to its twists by all characters of `L` trivial on `K`. Then the coinduction to `L` of
the restriction of `τ` to `K` is isomorphic to `[L : K]` copies of `τ`. The coinduced functions
are the `y ↦ τ y (∑_χ χ(y K) x_χ)` for the characters `χ` of `L ⧸ K`, which identifies the
coinduction with the product of the twists of `τ` by these characters. -/
theorem nonempty_coind_restriction_equiv_pi (hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ K)
    (htwist : ∀ χ : L →* ℂˣ, K ≤ χ.ker → Nonempty (τ.Equiv (Langlands.twist χ τ))) :
    Nonempty ((Representation.coind K.subtype (τ.comp K.subtype)).Equiv
      (piRepresentation fun _ : Fin K.index => τ)) := by
  classical
  let : CommGroup (L ⧸ K) := CharacterSeparation.quotientCommGroup K hcomm
  let : Fintype (L ⧸ K) := Fintype.ofFinite _
  let : Fintype (L ⧸ K →* ℂˣ) := @Fintype.ofFinite _ finite_characters
  let mk : L →* L ⧸ K := QuotientGroup.mk' K
  let lift : (L ⧸ K →* ℂˣ) → (L →* ℂˣ) := fun χ => χ.comp mk
  have hmkK : ∀ k ∈ K, mk k = 1 := fun k hk => (QuotientGroup.eq_one_iff k).mpr hk
  have hlift : ∀ χ : L ⧸ K →* ℂˣ, K ≤ (lift χ).ker := fun χ g hg => by
    change χ (mk g) = 1
    rw [hmkK g hg, map_one]
  have hn : (Fintype.card (L ⧸ K) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let W := coindV K.subtype (τ.comp K.subtype)
  let sumv : ((L ⧸ K →* ℂˣ) → X) → L ⧸ K → X := fun x a => ∑ χ, ((χ a : ℂˣ) : ℂ) • x χ
  have hmem : ∀ x, (fun y => τ y (sumv x (mk y))) ∈ W := by
    intro x
    rw [mem_coindV]
    intro k y
    change τ (k.1 * y) (sumv x (mk (k.1 * y))) = τ k.1 (τ y (sumv x (mk y)))
    rw [map_mul mk, hmkK k.1 k.2, one_mul, map_mul τ, Module.End.mul_apply]
  let Ψ : ((L ⧸ K →* ℂˣ) → X) →ₗ[ℂ] W :=
    { toFun := fun x => ⟨fun y => τ y (sumv x (mk y)), hmem x⟩
      map_add' := fun x x' => Subtype.ext (funext fun y => by
        change τ y (sumv (x + x') (mk y)) = τ y (sumv x (mk y)) + τ y (sumv x' (mk y))
        rw [← map_add]
        congr 1
        simp only [sumv, Pi.add_apply, smul_add, Finset.sum_add_distrib])
      map_smul' := fun c x => Subtype.ext (funext fun y => by
        change τ y (sumv (c • x) (mk y)) = c • τ y (sumv x (mk y))
        rw [← map_smul]
        congr 1
        simp only [sumv, Finset.smul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Pi.smul_apply, smul_comm]) }
  let v : W → L ⧸ K → X := fun f a => τ a.out⁻¹ (f.1 a.out)
  let Φ : W → ((L ⧸ K →* ℂˣ) → X) := fun f χ =>
    (Fintype.card (L ⧸ K) : ℂ)⁻¹ • ∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) • v f a
  -- orthogonality over the elements of `L ⧸ K`
  have horth_self : ∀ χ : L ⧸ K →* ℂˣ,
      ∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) * ((χ a : ℂˣ) : ℂ) = Fintype.card (L ⧸ K) := by
    intro χ
    have h1 : ∀ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) * ((χ a : ℂˣ) : ℂ) = 1 := fun a => by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have horth_ne : ∀ χ χ' : L ⧸ K →* ℂˣ, χ' ≠ χ →
      ∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) * ((χ' a : ℂˣ) : ℂ) = 0 := by
    intro χ χ' hne
    have h := sum_character_val (χ⁻¹ * χ')
    rw [ite_eq_right (fun h1 => hne (inv_mul_eq_one.mp h1).symm)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_inv, Units.val_mul]
  -- orthogonality over the characters of `L ⧸ K`
  have hsum2 : ∀ b a : L ⧸ K, ∑ χ : L ⧸ K →* ℂˣ, ((χ b : ℂˣ) : ℂ) * ((χ a⁻¹ : ℂˣ) : ℂ) =
      ∑ χ : L ⧸ K →* ℂˣ, ((χ (b * a⁻¹) : ℂˣ) : ℂ) := fun b a =>
    Finset.sum_congr rfl fun χ _ => by rw [map_mul, Units.val_mul]
  have hleft : ∀ x, Φ (Ψ x) = x := by
    intro x
    funext χ
    have h1 : ∀ a : L ⧸ K, v (Ψ x) a = sumv x a := by
      intro a
      change τ a.out⁻¹ (τ a.out (sumv x (mk a.out))) = sumv x a
      rw [Representation.inv_self_apply]
      congr 1
      exact QuotientGroup.out_eq' a
    have h2 : ∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) • sumv x a =
        ∑ χ' : L ⧸ K →* ℂˣ,
          (∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) * ((χ' a : ℂˣ) : ℂ)) • x χ' := by
      simp only [sumv, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    change (Fintype.card (L ⧸ K) : ℂ)⁻¹ • ∑ a : L ⧸ K, ((χ a⁻¹ : ℂˣ) : ℂ) • v (Ψ x) a = x χ
    simp only [h1]
    rw [h2, Fintype.sum_eq_single χ]
    · rw [horth_self, smul_smul, inv_mul_cancel₀ hn, one_smul]
    · intro χ' hχ'
      rw [horth_ne χ χ' hχ', zero_smul]
  have hright : ∀ f, Ψ (Φ f) = f := by
    intro f
    refine Subtype.ext (funext fun y => ?_)
    change τ y (sumv (Φ f) (mk y)) = f.1 y
    have h2 : sumv (Φ f) (mk y) = (Fintype.card (L ⧸ K) : ℂ)⁻¹ •
        ∑ a : L ⧸ K, (∑ χ : L ⧸ K →* ℂˣ,
          ((χ (mk y) : ℂˣ) : ℂ) * ((χ a⁻¹ : ℂˣ) : ℂ)) • v f a := by
      simp only [sumv, Φ, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun χ _ => ?_
      congr 1
      ring
    have hv : v f (mk y) = τ y⁻¹ (f.1 y) := coind_restriction_apply_out K τ f y
    rw [h2, Fintype.sum_eq_single (mk y)]
    · rw [hsum2, mul_inv_cancel, sum_characters_apply, ite_eq_left rfl, smul_smul,
        inv_mul_cancel₀ hn, one_smul, hv, Representation.self_inv_apply]
    · intro a ha
      rw [hsum2, sum_characters_apply, ite_eq_right, zero_smul]
      intro h
      exact ha (mul_inv_eq_one.mp h).symm
  let Ψe : ((L ⧸ K →* ℂˣ) → X) ≃ₗ[ℂ] W :=
    { Ψ with invFun := Φ, left_inv := hleft, right_inv := hright }
  let E : (piRepresentation fun χ : L ⧸ K →* ℂˣ => Langlands.twist (lift χ) τ).Equiv
      (Representation.coind K.subtype (τ.comp K.subtype)) :=
    Representation.Equiv.mk Ψe fun g => LinearMap.ext fun x => Subtype.ext (funext fun y => by
      change τ y (sumv (fun χ => ((χ (mk g) : ℂˣ) : ℂ) • τ g (x χ)) (mk y)) =
        τ (y * g) (sumv x (mk (y * g)))
      rw [map_mul τ, Module.End.mul_apply, map_mul mk]
      congr 1
      simp only [sumv, map_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [map_smul, map_mul, Units.val_mul, smul_smul])
  let eT : (piRepresentation fun χ : L ⧸ K →* ℂˣ => Langlands.twist (lift χ) τ).Equiv
      (piRepresentation fun _ : L ⧸ K →* ℂˣ => τ) :=
    piRepresentationCongr fun χ => (Classical.choice (htwist (lift χ) (hlift χ))).symm
  have hcard : Fintype.card (L ⧸ K →* ℂˣ) = K.index := by
    rw [Fintype.card_eq_nat_card, card_characters_eq]
    rfl
  exact ⟨E.symm.trans (eT.trans (piRepresentationReindex (Fintype.equivFinOfCardEq hcard) τ))⟩

end Restriction

section Restricted

variable {L : Type uL} [Group L] (Z : Subgroup L) {Q : Type uQ} [Group Q] (φ : Q →* L)
  (hZ : Z ≤ Subgroup.center L) (ω : Z →* ℂˣ) {X : Type uX} [AddCommGroup X] [Module ℂ X]
  (τ : Representation ℂ L X)

/-- The pullback along `φ` of a representation of `L` on which `Z` acts through `ω` is
compatible with `φ` and `ω`. -/
theorem centralDescentCompatible_comp (hτ : ∀ (z : Z) (v : X), τ z v = (ω z : ℂ) • v) :
    CentralDescentCompatible Z φ ω (τ.comp φ) where
  ker_le q hq := by
    rw [MonoidHom.mem_ker] at hq ⊢
    refine Units.ext ?_
    rw [asGroupHom_apply, Units.val_one]
    change τ (φ q) = 1
    rw [hq, map_one]
  compat q hq v := hτ ⟨φ q, hq⟩ v

/-- The extension to `Z ⊔ φ(Q)` of the pullback of `τ` along `φ` is the restriction of `τ`. -/
theorem centralExtension_comp (h : CentralDescentCompatible Z φ ω (τ.comp φ))
    (hτ : ∀ (z : Z) (v : X), τ z v = (ω z : ℂ) • v) :
    centralExtension Z φ hZ ω (τ.comp φ) h = τ.comp (Z ⊔ φ.range).subtype := by
  ext k v
  obtain ⟨z, q, rfl⟩ := exists_eq_commutingProductHom Z φ hZ k
  rw [centralExtension_mk]
  change (ω z : ℂ) • τ (φ q) v = τ ((z : L) * φ q) v
  rw [map_mul, Module.End.mul_apply, hτ]

/-- Let `Z ⊔ φ(Q)` be normal of finite index in `L` and contain every commutator, and let `τ` be
a representation of `L` on which `Z` acts through `ω`, isomorphic to its twists by all
characters trivial on `Z ⊔ φ(Q)`. Then the central coinduction of the pullback of `τ` along `φ`
is isomorphic to `[L : Z ⊔ φ(Q)]` copies of `τ`. -/
theorem nonempty_centralCoind_comp_equiv_pi [(Z ⊔ φ.range).Normal] [(Z ⊔ φ.range).FiniteIndex]
    (hτ : ∀ (z : Z) (v : X), τ z v = (ω z : ℂ) • v)
    (hcomm : ∀ x y : L, x * y * x⁻¹ * y⁻¹ ∈ Z ⊔ φ.range)
    (htwist : ∀ χ : L →* ℂˣ, Z ⊔ φ.range ≤ χ.ker → Nonempty (τ.Equiv (Langlands.twist χ τ)))
    (h : CentralDescentCompatible Z φ ω (τ.comp φ)) :
    Nonempty ((centralCoind Z φ hZ ω (τ.comp φ) h).Equiv
      (piRepresentation fun _ : Fin (Z ⊔ φ.range).index => τ)) := by
  unfold centralCoind
  rw [centralExtension_comp Z φ hZ ω τ h hτ]
  exact nonempty_coind_restriction_equiv_pi (Z ⊔ φ.range) τ hcomm htwist

end Restricted

end Langlands.Clifford

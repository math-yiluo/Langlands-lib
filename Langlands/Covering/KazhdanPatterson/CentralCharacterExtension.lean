import Langlands.Covering.KazhdanPatterson.GenuineSmooth
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.RepresentationTheory.Irreducible

/-! # Extension of a representation by a character of a commuting subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

open scoped Pointwise

universe uk uA uG uV uW

section Algebraic

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))

/-- Multiplication from the product of two commuting subgroups to the subgroup they generate. -/
def commutingProductHom : Z × H →* ↥(Z ⊔ H) :=
  MonoidHom.noncommCoprod (Subgroup.inclusion le_sup_left) (Subgroup.inclusion le_sup_right)
    (fun z h => Subtype.ext (hZH z.property h.val h.property).symm)

@[simp]
theorem coe_commutingProductHom (x : Z × H) :
    (commutingProductHom Z H hZH x : G) = x.1 * x.2 := rfl

theorem commutingProductHom_eq_mul (z : Z) (h : H) :
    commutingProductHom Z H hZH (z, h) =
      Subgroup.inclusion le_sup_left z * Subgroup.inclusion le_sup_right h := rfl

/-- Every element of the generated subgroup is a product `z * h`. -/
theorem commutingProductHom_surjective : Function.Surjective (commutingProductHom Z H hZH) := by
  rintro ⟨x, hx⟩
  have hx' : x ∈ (Z : Set G) * (H : Set G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right Z H
      (hZH.trans (Subgroup.centralizer_le_normalizer _))]
    exact hx
  obtain ⟨z, hz, h, hh, rfl⟩ := Set.mem_mul.mp hx'
  exact ⟨(⟨z, hz⟩, ⟨h, hh⟩), Subtype.ext rfl⟩

variable {k : Type uk} [CommRing k] {V : Type uV} [AddCommGroup V] [Module k V]
  (ω : Z →* kˣ) (ρ : Representation k H V)

/-- On the intersection of the two subgroups the representation acts through the character. -/
def CentralCharacterCompatible : Prop :=
  ∀ (z : Z) (hz : (z : G) ∈ H) (v : V), ρ ⟨z, hz⟩ v = (ω z : k) • v

private def productAction : Z × H →* (V →ₗ[k] V)ˣ :=
  MonoidHom.noncommCoprod
    ((Units.map (algebraMap k (Module.End k V)).toMonoidHom).comp ω) ρ.asGroupHom
    (fun _ _ => Units.ext (Algebra.commutes _ _))

private theorem productAction_apply (z : Z) (h : H) (v : V) :
    (productAction Z H ω ρ (z, h) : V →ₗ[k] V) v = (ω z : k) • ρ h v := rfl

variable (hω : CentralCharacterCompatible Z H ω ρ)

include hZH hω in
private theorem ker_le_ker_productAction :
    (commutingProductHom Z H hZH).ker ≤ (productAction Z H ω ρ).ker := by
  rintro ⟨z, h⟩ hx
  have hzh : (z : G) * h = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hinv : ((z⁻¹ : Z) : G) = h := by
    rw [Subgroup.coe_inv]
    exact inv_eq_of_mul_eq_one_right hzh
  have hz : ((z⁻¹ : Z) : G) ∈ H := hinv ▸ h.property
  have hh : h = ⟨((z⁻¹ : Z) : G), hz⟩ := Subtype.ext hinv.symm
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  apply LinearMap.ext
  intro v
  change (ω z : k) • ρ h v = v
  rw [hh, hω z⁻¹ hz v, map_inv, smul_smul, Units.mul_inv, one_smul]

/-- The extension of `ρ` to `Z ⊔ H` in which `z * h` acts as `ω z • ρ h`. -/
def centralCharacterExtension : Representation k ↥(Z ⊔ H) V :=
  (Units.coeHom _).comp ((commutingProductHom Z H hZH).liftOfSurjective
    (commutingProductHom_surjective Z H hZH)
    ⟨productAction Z H ω ρ, ker_le_ker_productAction Z H hZH ω ρ hω⟩)

@[simp]
theorem centralCharacterExtension_product (z : Z) (h : H) (v : V) :
    centralCharacterExtension Z H hZH ω ρ hω (commutingProductHom Z H hZH (z, h)) v =
      (ω z : k) • ρ h v := by
  simp only [centralCharacterExtension, MonoidHom.comp_apply,
    MonoidHom.liftOfRightInverse_comp_apply, Units.coeHom_apply]
  rfl

/-- The extension restricts to the given representation. -/
@[simp]
theorem centralCharacterExtension_inclusion_right (h : H) :
    centralCharacterExtension Z H hZH ω ρ hω (Subgroup.inclusion le_sup_right h) = ρ h := by
  ext v
  have hv := centralCharacterExtension_product Z H hZH ω ρ hω 1 h v
  rw [map_one, Units.val_one, one_smul] at hv
  have he : commutingProductHom Z H hZH (1, h) = Subgroup.inclusion le_sup_right h :=
    Subtype.ext (one_mul _)
  rw [← he]
  exact hv

/-- The commuting subgroup acts through the character. -/
@[simp]
theorem centralCharacterExtension_inclusion_left (z : Z) (v : V) :
    centralCharacterExtension Z H hZH ω ρ hω (Subgroup.inclusion le_sup_left z) v = (ω z : k) • v := by
  have hv := centralCharacterExtension_product Z H hZH ω ρ hω z 1 v
  rw [map_one, Module.End.one_apply] at hv
  have he : commutingProductHom Z H hZH (z, 1) = Subgroup.inclusion le_sup_left z :=
    Subtype.ext (mul_one _)
  rw [← he]
  exact hv

include hZH in
/-- A representation of `Z ⊔ H` with the two prescribed restrictions is the extension. -/
theorem eq_centralCharacterExtension (π : Representation k ↥(Z ⊔ H) V)
    (hH : ∀ h : H, π (Subgroup.inclusion le_sup_right h) = ρ h)
    (hZ : ∀ (z : Z) (v : V), π (Subgroup.inclusion le_sup_left z) v = (ω z : k) • v) :
    π = centralCharacterExtension Z H hZH ω ρ hω := by
  apply MonoidHom.ext
  intro x
  obtain ⟨⟨z, h⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
  ext v
  rw [centralCharacterExtension_product, commutingProductHom_eq_mul, map_mul,
    Module.End.mul_apply, hZ, hH]

/-- Compatibility on the intersection is necessary for an extension to exist. -/
theorem centralCharacterCompatible_of_extension (π : Representation k ↥(Z ⊔ H) V)
    (hH : ∀ h : H, π (Subgroup.inclusion le_sup_right h) = ρ h)
    (hZ : ∀ (z : Z) (v : V), π (Subgroup.inclusion le_sup_left z) v = (ω z : k) • v) :
    CentralCharacterCompatible Z H ω ρ := by
  intro z hz v
  have he : Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H) ⟨z, hz⟩ = Subgroup.inclusion le_sup_left z :=
    Subtype.ext rfl
  rw [← hH, he, hZ]

variable {W : Type uW} [AddCommGroup W] [Module k W] (ρ' : Representation k H W)
  (hω' : CentralCharacterCompatible Z H ω ρ')

/-- An intertwining map of the given representations intertwines their extensions. -/
def centralCharacterExtensionMap (f : ρ.IntertwiningMap ρ') :
    (centralCharacterExtension Z H hZH ω ρ hω).IntertwiningMap
      (centralCharacterExtension Z H hZH ω ρ' hω') :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (fun x v => by
    obtain ⟨⟨z, h⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
    rw [centralCharacterExtension_product, centralCharacterExtension_product, map_smul]
    exact congrArg _ (f.isIntertwining _ _ h v))

/-- An intertwining map of the extensions intertwines the given representations. -/
def centralCharacterRestrictionMap
    (f : (centralCharacterExtension Z H hZH ω ρ hω).IntertwiningMap
      (centralCharacterExtension Z H hZH ω ρ' hω')) : ρ.IntertwiningMap ρ' :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (fun h v => by
    have hf := f.isIntertwining _ _ (Subgroup.inclusion le_sup_right h) v
    rwa [centralCharacterExtension_inclusion_right, centralCharacterExtension_inclusion_right] at hf)

/-- The subrepresentations of the extension are those of the given representation. -/
def centralCharacterExtensionSubrepresentationIso :
    Subrepresentation (centralCharacterExtension Z H hZH ω ρ hω) ≃o Subrepresentation ρ where
  toFun U := ⟨U.toSubmodule, fun h v hv => by
    rw [← centralCharacterExtension_inclusion_right Z H hZH ω ρ hω h]
    exact U.apply_mem_toSubmodule _ hv⟩
  invFun U := ⟨U.toSubmodule, fun x v hv => by
    obtain ⟨⟨z, h⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
    rw [centralCharacterExtension_product]
    exact U.toSubmodule.smul_mem _ (U.apply_mem_toSubmodule h hv)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Algebraic

section Irreducible

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))
  {k : Type uk} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]
  (ω : Z →* kˣ) (ρ : Representation k H V) (hω : CentralCharacterCompatible Z H ω ρ)

/-- The extension is irreducible exactly when the given representation is. -/
theorem isIrreducible_centralCharacterExtension_iff :
    (centralCharacterExtension Z H hZH ω ρ hω).IsIrreducible ↔ ρ.IsIrreducible :=
  OrderIso.isSimpleOrder_iff (centralCharacterExtensionSubrepresentationIso Z H hZH ω ρ hω)

end Irreducible

section Smooth

variable {G : Type uG} [Group G] [TopologicalSpace G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))
  {k : Type uk} [CommRing k] {V : Type uV} [AddCommGroup V] [Module k V]
  (ω : Z →* kˣ) (ρ : Representation k H V) (hω : CentralCharacterCompatible Z H ω ρ)

/-- For an open subgroup `H`, the extension of a smooth representation is smooth. -/
theorem isSmooth_centralCharacterExtension (hH : IsOpen (H : Set G)) (hρ : IsSmooth ρ) :
    IsSmooth (centralCharacterExtension Z H hZH ω ρ hω) := by
  intro v
  obtain ⟨K, hK⟩ := hρ v
  let K' : Subgroup ↥(Z ⊔ H) := (K.toSubgroup.map H.subtype).comap (Z ⊔ H).subtype
  have hopen : IsOpen (K' : Set ↥(Z ⊔ H)) := by
    have hG : IsOpen ((K.toSubgroup.map H.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact hH.isOpenMap_subtype_val _ K.isOpen
    exact hG.preimage continuous_subtype_val
  refine ⟨⟨K', hopen⟩, ?_⟩
  rintro ⟨x, y, hy, hxy⟩
  have hx : x = Subgroup.inclusion le_sup_right y := Subtype.ext hxy.symm
  change centralCharacterExtension Z H hZH ω ρ hω x v = v
  rw [hx, centralCharacterExtension_inclusion_right]
  exact hK ⟨y, hy⟩

end Smooth

section Genuine

variable {G : Type uG} [Group G] [TopologicalSpace G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))
  {A : Type uA} [CommGroup A] (ι : A →* G) (hι : ∀ a, ι a ∈ H) (ε : FaithfulCoefficientCharacter A)

/-- The genuine smooth extension to `Z ⊔ H` of a genuine smooth representation of an open
subgroup `H` by a compatible character of a commuting subgroup `Z`. -/
def genuineCentralCharacterExtension (hH : IsOpen (H : Set G)) (ω : Z →* ℂˣ)
    (τ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict H hι) ε)
    (hω : CentralCharacterCompatible Z H ω τ.obj.representation) :
    GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict (Z ⊔ H) (fun a => le_sup_right (a := Z) (hι a))) ε :=
  ⟨SmoothRep.of (centralCharacterExtension Z H hZH ω τ.obj.representation hω)
      (isSmooth_centralCharacterExtension Z H hZH ω τ.obj.representation hω hH τ.obj.isSmooth),
    fun a v => by
      change centralCharacterExtension Z H hZH ω τ.obj.representation hω
        (Subgroup.inclusion le_sup_right (ι.codRestrict H hι a)) v = _
      rw [centralCharacterExtension_inclusion_right]
      exact τ.property a v⟩

end Genuine
end Langlands.KazhdanPatterson

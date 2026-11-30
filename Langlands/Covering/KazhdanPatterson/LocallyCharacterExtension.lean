import Langlands.Covering.KazhdanPatterson.CentralCharacterExtension
import Langlands.Covering.KazhdanPatterson.LocallyUnipotentRoot
import Langlands.Representation.Exponents.Central

/-! # Extension of a locally-`χ` representation across a commuting abelian subgroup -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe uk uA uG uV uW

section Commuting

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))
  {k : Type uk} [CommRing k] {V : Type uV} [AddCommGroup V] [Module k V]
  (σ : Z →* Module.End k V) (ρ : Representation k H V)

/-- The operators `σ z` commute with the representation `ρ` of `H` and agree with it on
`Z ∩ H`. -/
def CommutingCompatible : Prop :=
  (∀ (z : Z) (h : H), Commute (σ z) (ρ h)) ∧ ∀ (z : Z) (hz : (z : G) ∈ H), σ z = ρ ⟨z, hz⟩

private def commutingProductAction (hσ : CommutingCompatible Z H σ ρ) :
    Z × H →* (V →ₗ[k] V)ˣ :=
  MonoidHom.noncommCoprod σ.toHomUnits ρ.asGroupHom (fun z h => Units.ext (hσ.1 z h))

include hZH in
private theorem ker_le_ker_commutingProductAction (hσ : CommutingCompatible Z H σ ρ) :
    (commutingProductHom Z H hZH).ker ≤ (commutingProductAction Z H σ ρ hσ).ker := by
  rintro ⟨z, h⟩ hx
  have hzh : (z : G) * h = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
  have hz : (z : G) ∈ H := by
    rw [eq_inv_of_mul_eq_one_left hzh]
    exact H.inv_mem h.property
  have hh : h = (⟨z, hz⟩ : H)⁻¹ := Subtype.ext (inv_eq_of_mul_eq_one_right hzh).symm
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change σ z * ρ h = 1
  rw [hσ.2 z hz, hh, ← map_mul, mul_inv_cancel, map_one]

/-- The representation of `Z ⊔ H` in which `z * h` acts as `σ z * ρ h`. -/
def commutingExtension (hσ : CommutingCompatible Z H σ ρ) : Representation k ↥(Z ⊔ H) V :=
  (Units.coeHom _).comp ((commutingProductHom Z H hZH).liftOfSurjective
    (commutingProductHom_surjective Z H hZH)
    ⟨commutingProductAction Z H σ ρ hσ, ker_le_ker_commutingProductAction Z H hZH σ ρ hσ⟩)

variable (hσ : CommutingCompatible Z H σ ρ)

@[simp]
theorem commutingExtension_product (z : Z) (h : H) :
    commutingExtension Z H hZH σ ρ hσ (commutingProductHom Z H hZH (z, h)) = σ z * ρ h := by
  simp only [commutingExtension, MonoidHom.comp_apply,
    MonoidHom.liftOfRightInverse_comp_apply, Units.coeHom_apply]
  rfl

/-- The extension restricts to `ρ` on `H`. -/
@[simp]
theorem commutingExtension_inclusion_right (h : H) :
    commutingExtension Z H hZH σ ρ hσ (Subgroup.inclusion le_sup_right h) = ρ h := by
  have he : commutingProductHom Z H hZH (1, h) = Subgroup.inclusion le_sup_right h :=
    Subtype.ext (one_mul _)
  rw [← he, commutingExtension_product, map_one, one_mul]

/-- The extension restricts to `σ` on `Z`. -/
@[simp]
theorem commutingExtension_inclusion_left (z : Z) :
    commutingExtension Z H hZH σ ρ hσ (Subgroup.inclusion le_sup_left z) = σ z := by
  have he : commutingProductHom Z H hZH (z, 1) = Subgroup.inclusion le_sup_left z :=
    Subtype.ext (mul_one _)
  rw [← he, commutingExtension_product, map_one, mul_one]

include hZH in
/-- A representation of `Z ⊔ H` restricting to `σ` on `Z` and to `ρ` on `H` is the
extension. -/
theorem eq_commutingExtension (π : Representation k ↥(Z ⊔ H) V)
    (hH : ∀ h : H, π (Subgroup.inclusion le_sup_right h) = ρ h)
    (hZ : ∀ z : Z, π (Subgroup.inclusion le_sup_left z) = σ z) :
    π = commutingExtension Z H hZH σ ρ hσ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨⟨z, h⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
  rw [commutingExtension_product, commutingProductHom_eq_mul, map_mul, hZ, hH]

variable {W : Type uW} [AddCommGroup W] [Module k W] (σ' : Z →* Module.End k W)
  (ρ' : Representation k H W) (hσ' : CommutingCompatible Z H σ' ρ')

/-- An intertwining map of `ρ` and `ρ'` that also intertwines `σ` and `σ'` intertwines the
extensions. -/
def commutingExtensionMap (f : ρ.IntertwiningMap ρ')
    (hf : ∀ (z : Z) (v : V), f (σ z v) = σ' z (f v)) :
    (commutingExtension Z H hZH σ ρ hσ).IntertwiningMap
      (commutingExtension Z H hZH σ' ρ' hσ') :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (fun x v => by
    obtain ⟨⟨z, h⟩, rfl⟩ := commutingProductHom_surjective Z H hZH x
    rw [commutingExtension_product, commutingExtension_product, Module.End.mul_apply,
      Module.End.mul_apply]
    change f (σ z (ρ h v)) = σ' z (ρ' h (f v))
    rw [hf, f.isIntertwining])

/-- An intertwining map of the extensions intertwines `ρ` and `ρ'`. -/
def commutingRestrictionMap
    (f : (commutingExtension Z H hZH σ ρ hσ).IntertwiningMap
      (commutingExtension Z H hZH σ' ρ' hσ')) : ρ.IntertwiningMap ρ' :=
  f.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ (fun h v => by
    have hf := f.isIntertwining _ _ (Subgroup.inclusion le_sup_right h) v
    rwa [commutingExtension_inclusion_right, commutingExtension_inclusion_right] at hf)

include hZH in
/-- Every `z ∈ Z` has its `[Z ⊔ H : H]`-th power in `H`; when this index is finite, it is a
nonzero exponent `d` with `z ^ d ∈ H` for all `z ∈ Z`. -/
theorem pow_relIndex_sup_mem (z : Z) : (z : G) ^ H.relIndex (Z ⊔ H) ∈ H := by
  have : (H.subgroupOf (Z ⊔ H)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_right).mpr
      (sup_le (hZH.trans (Subgroup.centralizer_le_normalizer _)) Subgroup.le_normalizer)
  exact Subgroup.mem_subgroupOf.mp
    (Subgroup.pow_index_mem (H.subgroupOf (Z ⊔ H)) ⟨z, le_sup_left (a := Z) z.property⟩)

end Commuting

section CommutingSmooth

variable {G : Type uG} [Group G] [TopologicalSpace G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G))
  {k : Type uk} [CommRing k] {V : Type uV} [AddCommGroup V] [Module k V]
  (σ : Z →* Module.End k V) (ρ : Representation k H V) (hσ : CommutingCompatible Z H σ ρ)

/-- For an open subgroup `H`, the extension of a smooth representation is smooth. -/
theorem isSmooth_commutingExtension (hH : IsOpen (H : Set G)) (hρ : IsSmooth ρ) :
    IsSmooth (commutingExtension Z H hZH σ ρ hσ) := by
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
  change commutingExtension Z H hZH σ ρ hσ x v = v
  rw [hx, commutingExtension_inclusion_right]
  exact hK ⟨y, hy⟩

end CommutingSmooth

section Locally

variable {k : Type uk} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]

/-- A representation `π` of `K` is locally-`χ` along `j : Y →* K` if every vector is killed by
a power of all the operators `π (j y) - χ y`, with an exponent common to all `y`. -/
def IsLocallyCharacter {K : Type*} [Group K] {Y : Type*} [Group Y]
    (π : Representation k K V) (j : Y →* K) (χ : Y →* kˣ) : Prop :=
  ∀ v : V, ∃ m : ℕ, ∀ y : Y, ((π (j y) - algebraMap k (Module.End k V) (χ y)) ^ m) v = 0

/-- Along the inclusion of the center, local `χ`-ness says that every vector lies in the
Library's generalized central-character space `generalizedCentralCharacterSpace π χ`. -/
theorem isLocallyCharacter_subtype_center_iff {K : Type*} [Group K] (π : Representation k K V)
    (χ : Subgroup.center K →* kˣ) :
    IsLocallyCharacter π (Subgroup.center K).subtype χ ↔
      ∀ v : V, v ∈ generalizedCentralCharacterSpace π χ := by
  simp only [IsLocallyCharacter, mem_generalizedCentralCharacterSpace,
    Algebra.algebraMap_eq_smul_one, Subgroup.coe_subtype]

/-- If `(X - c) ^ m` kills `v` for a nonzero scalar `c`, then so does `(c⁻¹ • X - 1) ^ m`. -/
theorem inv_smul_sub_one_pow_apply {X : Module.End k V} {c : k} (hc : c ≠ 0) {m : ℕ} {v : V}
    (h : ((X - algebraMap k (Module.End k V) c) ^ m) v = 0) : ((c⁻¹ • X - 1) ^ m) v = 0 := by
  have e : c⁻¹ • X - 1 = c⁻¹ • (X - algebraMap k (Module.End k V) c) := by
    rw [smul_sub, Algebra.smul_def c⁻¹ (algebraMap k _ c), ← map_mul, inv_mul_cancel₀ hc,
      map_one]
  rw [e, smul_pow, LinearMap.smul_apply, h, smul_zero]

/-- If `(U - 1) ^ m` kills `v`, then so does `(c • U - c) ^ m`. -/
theorem smul_sub_pow_apply {U : Module.End k V} (c : k) {m : ℕ} {v : V}
    (h : ((U - 1) ^ m) v = 0) : ((c • U - algebraMap k (Module.End k V) c) ^ m) v = 0 := by
  have e : c • U - algebraMap k (Module.End k V) c = c • (U - 1) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one]
  rw [e, smul_pow, LinearMap.smul_apply, h, smul_zero]

variable {G : Type uG} [Group G] (Z H : Subgroup G) (χ : Z →* kˣ) (ρ : Representation k H V)

/-- The representation `ρ` of `H` is locally-`χ` on `Z ∩ H`: every vector is killed by a power
of all the operators `ρ z - χ z` for `z ∈ Z ∩ H`, with an exponent common to all `z`. -/
def LocallyCharacterCompatible : Prop :=
  ∀ v : V, ∃ m : ℕ, ∀ (z : Z) (hz : (z : G) ∈ H),
    ((ρ ⟨z, hz⟩ - algebraMap k (Module.End k V) (χ z)) ^ m) v = 0

/-- The normalized operator `χ(z)⁻¹ ρ(z)` for `z ∈ Z ∩ H`. -/
def normalizedAction (z : Z) (hz : (z : G) ∈ H) : Module.End k V :=
  (χ z : k)⁻¹ • ρ ⟨z, hz⟩

theorem normalizedAction_one : normalizedAction Z H χ ρ 1 H.one_mem = 1 := by
  rw [normalizedAction, map_one, Units.val_one, inv_one, one_smul]
  exact map_one ρ

theorem normalizedAction_mul (z₁ z₂ : Z) (h₁ : (z₁ : G) ∈ H) (h₂ : (z₂ : G) ∈ H)
    (h₁₂ : ((z₁ * z₂ : Z) : G) ∈ H) :
    normalizedAction Z H χ ρ (z₁ * z₂) h₁₂ =
      normalizedAction Z H χ ρ z₁ h₁ * normalizedAction Z H χ ρ z₂ h₂ := by
  have e : (⟨((z₁ * z₂ : Z) : G), h₁₂⟩ : H) = ⟨z₁, h₁⟩ * ⟨z₂, h₂⟩ := Subtype.ext rfl
  rw [normalizedAction, normalizedAction, normalizedAction, e, map_mul, map_mul, Units.val_mul,
    mul_inv, smul_mul_smul_comm]

theorem normalizedAction_pow (z : Z) (hz : (z : G) ∈ H) (n : ℕ)
    (hzn : ((z ^ n : Z) : G) ∈ H) :
    normalizedAction Z H χ ρ (z ^ n) hzn = normalizedAction Z H χ ρ z hz ^ n := by
  have e : (⟨((z ^ n : Z) : G), hzn⟩ : H) = ⟨z, hz⟩ ^ n := Subtype.ext rfl
  rw [normalizedAction, normalizedAction, e, map_pow, map_pow, Units.val_pow_eq_pow_val, smul_pow,
    inv_pow]

variable {Z H χ ρ}

/-- On `Z ∩ H` the normalized operators of a locally-`χ` representation are locally unipotent,
with a common exponent. -/
theorem LocallyCharacterCompatible.exists_normalizedAction (hρ : LocallyCharacterCompatible Z H χ ρ)
    (v : V) : ∃ m : ℕ, ∀ (z : Z) (hz : (z : G) ∈ H),
      ((normalizedAction Z H χ ρ z hz - 1) ^ m) v = 0 := by
  obtain ⟨m, hm⟩ := hρ v
  exact ⟨m, fun z hz => inv_smul_sub_one_pow_apply (Units.ne_zero _) (hm z hz)⟩

theorem LocallyCharacterCompatible.isLocallyUnipotent (hρ : LocallyCharacterCompatible Z H χ ρ)
    (z : Z) (hz : (z : G) ∈ H) : IsLocallyUnipotent (normalizedAction Z H χ ρ z hz) :=
  fun v => by
    obtain ⟨m, hm⟩ := hρ.exists_normalizedAction v
    exact ⟨m, hm z hz⟩

/-- Local `χ`-ness on `Z ∩ H` only involves the values of `χ` on `Z ∩ H`. -/
theorem LocallyCharacterCompatible.congr {χ' : Z →* kˣ}
    (hχ : ∀ (z : Z), (z : G) ∈ H → χ' z = χ z) (hρ : LocallyCharacterCompatible Z H χ ρ) :
    LocallyCharacterCompatible Z H χ' ρ := fun v => by
  obtain ⟨m, hm⟩ := hρ v
  exact ⟨m, fun z hz => by rw [hχ z hz]; exact hm z hz⟩

/-- A representation on which `Z ∩ H` acts through `χ` is locally-`χ` on `Z ∩ H`. -/
theorem LocallyCharacterCompatible.of_centralCharacterCompatible
    (hω : CentralCharacterCompatible Z H χ ρ) : LocallyCharacterCompatible Z H χ ρ := fun v =>
  ⟨1, fun z hz => by
    rw [pow_one, LinearMap.sub_apply, hω z hz v, Module.algebraMap_end_apply, sub_self]⟩

end Locally

section Restriction

variable {G : Type uG} [Group G] {Z H : Subgroup G}
  {k : Type uk} [Field k] {V : Type uV} [AddCommGroup V] [Module k V] {χ : Z →* kˣ}

/-- The restriction to `H` of a representation of `Z ⊔ H` that is locally-`χ` on `Z` is
locally-`χ` on `Z ∩ H`. -/
theorem locallyCharacterCompatible_of_isLocallyCharacter (π : Representation k ↥(Z ⊔ H) V)
    (hπ : IsLocallyCharacter π (Subgroup.inclusion le_sup_left) χ) :
    LocallyCharacterCompatible Z H χ (π.comp (Subgroup.inclusion le_sup_right)) := fun v => by
  obtain ⟨m, hm⟩ := hπ v
  refine ⟨m, fun z hz => ?_⟩
  have e : Subgroup.inclusion (le_sup_right : H ≤ Z ⊔ H) ⟨z, hz⟩ =
      Subgroup.inclusion le_sup_left z := Subtype.ext rfl
  rw [MonoidHom.comp_apply, e]
  exact hm z

end Restriction

section UnipotentRoot

variable {k : Type uk} [Field k] [CharZero k] {V : Type uV} [AddCommGroup V] [Module k V]

/-- Unipotent roots of equal endomorphisms are equal. -/
theorem unipotentRoot_congr {d : ℕ} {T T' : Module.End k V} (hT : IsLocallyUnipotent T)
    (hT' : IsLocallyUnipotent T') (h : T = T') : unipotentRoot d hT = unipotentRoot d hT' := by
  subst h
  rfl

/-- The unipotent root of the identity is the identity. -/
theorem unipotentRoot_eq_one {d : ℕ} (hd : d ≠ 0) {T : Module.End k V} (hT : IsLocallyUnipotent T)
    (h : T = 1) : unipotentRoot d hT = 1 := by
  refine (eq_unipotentRoot hd hT (S := 1) (fun v => ⟨1, ?_⟩) (by rw [one_pow, h])).symm
  rw [sub_self, pow_one, LinearMap.zero_apply]

end UnipotentRoot

section Extension

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G)) (hZZ : Z ≤ Subgroup.centralizer (Z : Set G))
  {k : Type uk} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]
  {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)
  (χ : Z →* kˣ) (ρ : Representation k H V) (hρ : LocallyCharacterCompatible Z H χ ρ)

/-- The operator `ψ(z ^ d)⁻¹ ρ(z ^ d)` of Kaplan–Lapid–Zou (3.6), with `ψ = χ` on `Z ∩ H`. -/
def rootBase (z : Z) : Module.End k V :=
  normalizedAction Z H χ ρ (z ^ d) (hdH z)

include hρ in
theorem isLocallyUnipotent_rootBase (z : Z) : IsLocallyUnipotent (rootBase Z H hdH χ ρ z) :=
  hρ.isLocallyUnipotent _ _

theorem rootBase_one : rootBase Z H hdH χ ρ 1 = 1 := by
  unfold rootBase
  rw [← normalizedAction_one Z H χ ρ]
  congr 1
  exact one_pow d

include hZZ in
/-- Elements of a subgroup contained in its own centralizer commute. -/
theorem commute_of_le_centralizer_self (z₁ z₂ : Z) : Commute z₁ z₂ :=
  Subtype.ext (hZZ z₂.property z₁ z₁.property)

include hZZ in
theorem rootBase_mul (z₁ z₂ : Z) :
    rootBase Z H hdH χ ρ (z₁ * z₂) = rootBase Z H hdH χ ρ z₁ * rootBase Z H hdH χ ρ z₂ := by
  have e : ((z₁ * z₂) ^ d : Z) = z₁ ^ d * z₂ ^ d := (commute_of_le_centralizer_self Z hZZ z₁ z₂).mul_pow d
  unfold rootBase
  rw [← normalizedAction_mul Z H χ ρ (z₁ ^ d) (z₂ ^ d) (hdH z₁) (hdH z₂)
    (by rw [← e]; exact hdH (z₁ * z₂))]
  congr 1

include hZZ in
theorem commute_rootBase (z₁ z₂ : Z) :
    Commute (rootBase Z H hdH χ ρ z₁) (rootBase Z H hdH χ ρ z₂) := by
  rw [Commute, SemiconjBy, ← rootBase_mul Z H hZZ hdH χ ρ, ← rootBase_mul Z H hZZ hdH χ ρ,
    (commute_of_le_centralizer_self Z hZZ z₁ z₂).eq]

include hZH in
theorem commute_representation_rootBase (h : H) (z : Z) :
    Commute (ρ h) (rootBase Z H hdH χ ρ z) := by
  have hc : Commute h ⟨(z : G) ^ d, hdH z⟩ :=
    Subtype.ext (hZH (Z.pow_mem z.property d) h h.property)
  exact ((hc.map ρ).smul_right _)

variable [CharZero k]

/-- The unipotent part `(ψ(z ^ d)⁻¹ ρ(z ^ d)) ^ (1 / d)` of the extended action of `z`. -/
def unipotentPart (z : Z) : Module.End k V :=
  unipotentRoot d (isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z)

include hd in
theorem unipotentPart_one : unipotentPart Z H hdH χ ρ hρ 1 = 1 :=
  unipotentRoot_eq_one hd _ (rootBase_one Z H hdH χ ρ)

include hZZ hd in
theorem unipotentPart_mul (z₁ z₂ : Z) :
    unipotentPart Z H hdH χ ρ hρ (z₁ * z₂) =
      unipotentPart Z H hdH χ ρ hρ z₁ * unipotentPart Z H hdH χ ρ hρ z₂ := by
  have h₁ := isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z₁
  have h₂ := isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z₂
  have hc := commute_rootBase Z H hZZ hdH χ ρ z₁ z₂
  rw [unipotentPart, unipotentRoot_congr _ (h₁.mul hc h₂) (rootBase_mul Z H hZZ hdH χ ρ z₁ z₂),
    unipotentRoot_mul hd hc h₁ h₂]
  rfl

include hZZ hd in
/-- The action `z ↦ χ(z) (ψ(z ^ d)⁻¹ ρ(z ^ d)) ^ (1 / d)` of `Z` from Kaplan–Lapid–Zou (3.6). -/
def locallyCharacterAction : Z →* Module.End k V where
  toFun z := (χ z : k) • unipotentPart Z H hdH χ ρ hρ z
  map_one' := by
    rw [unipotentPart_one Z H hd hdH χ ρ hρ, map_one, Units.val_one, one_smul]
  map_mul' z₁ z₂ := by
    rw [unipotentPart_mul Z H hZZ hd hdH χ ρ hρ, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem locallyCharacterAction_apply (z : Z) :
    locallyCharacterAction Z H hZZ hd hdH χ ρ hρ z =
      (χ z : k) • unipotentRoot d (isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z) := rfl

include hZH in
theorem commutingCompatible_locallyCharacterAction :
    CommutingCompatible Z H (locallyCharacterAction Z H hZZ hd hdH χ ρ hρ) ρ := by
  refine ⟨fun z h => ?_, fun z hz => ?_⟩
  · rw [locallyCharacterAction_apply]
    exact ((commute_unipotentRoot d _ (commute_representation_rootBase Z H hZH hdH χ ρ h z)).symm
      ).smul_left _
  · have hS := hρ.isLocallyUnipotent z hz
    have hSd : normalizedAction Z H χ ρ z hz ^ d = rootBase Z H hdH χ ρ z :=
      (normalizedAction_pow Z H χ ρ z hz d (hdH z)).symm
    rw [locallyCharacterAction_apply, ← eq_unipotentRoot hd _ hS hSd, normalizedAction, smul_smul,
      mul_inv_cancel₀ (Units.ne_zero _), one_smul]

/-- Kaplan–Lapid–Zou Lemma 3.4 (1), (3.6): the extension `τ[χ]` of a locally-`χ`
representation `ρ` of `H` to `Z ⊔ H`, in which `z ∈ Z` acts by
`χ(z) (ψ(z ^ d)⁻¹ ρ(z ^ d)) ^ (1 / d)`. -/
def locallyCharacterExtension : Representation k ↥(Z ⊔ H) V :=
  commutingExtension Z H hZH (locallyCharacterAction Z H hZZ hd hdH χ ρ hρ) ρ
    (commutingCompatible_locallyCharacterAction Z H hZH hZZ hd hdH χ ρ hρ)

@[simp]
theorem locallyCharacterExtension_inclusion_right (h : H) :
    locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ (Subgroup.inclusion le_sup_right h) =
      ρ h :=
  commutingExtension_inclusion_right Z H hZH _ ρ _ h

theorem locallyCharacterExtension_inclusion_left (z : Z) :
    locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ (Subgroup.inclusion le_sup_left z) =
      (χ z : k) • unipotentRoot d (isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z) :=
  commutingExtension_inclusion_left Z H hZH _ ρ _ z

theorem locallyCharacterExtension_product (z : Z) (h : H) :
    locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ (commutingProductHom Z H hZH (z, h)) =
      ((χ z : k) • unipotentRoot d (isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z)) * ρ h :=
  commutingExtension_product Z H hZH _ ρ _ z h

/-- The extension is locally-`χ` on `Z`. -/
theorem isLocallyCharacter_locallyCharacterExtension :
    IsLocallyCharacter (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ)
      (Subgroup.inclusion le_sup_left) χ := fun v => by
  obtain ⟨m, hm⟩ := hρ.exists_normalizedAction v
  refine ⟨m, fun z => ?_⟩
  rw [locallyCharacterExtension_inclusion_left]
  exact smul_sub_pow_apply _ (unipotentRoot_sub_one_pow_apply d _ (hm _ (hdH z)))

/-- Uniqueness in Kaplan–Lapid–Zou Lemma 3.4 (1): a representation of `Z ⊔ H` restricting to
`ρ` on `H` and locally-`χ` on `Z` is the extension. -/
theorem eq_locallyCharacterExtension (π : Representation k ↥(Z ⊔ H) V)
    (hH : ∀ h : H, π (Subgroup.inclusion le_sup_right h) = ρ h)
    (hπ : IsLocallyCharacter π (Subgroup.inclusion le_sup_left) χ) :
    π = locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ := by
  refine eq_commutingExtension Z H hZH _ ρ _ π hH fun z => ?_
  set S : Module.End k V := (χ z : k)⁻¹ • π (Subgroup.inclusion le_sup_left z) with hSdef
  have hS : IsLocallyUnipotent S := fun v => by
    obtain ⟨m, hm⟩ := hπ v
    exact ⟨m, inv_smul_sub_one_pow_apply (Units.ne_zero _) (hm z)⟩
  have hincl : Subgroup.inclusion (le_sup_left : Z ≤ Z ⊔ H) (z ^ d) =
      Subgroup.inclusion le_sup_right ⟨(z : G) ^ d, hdH z⟩ := Subtype.ext rfl
  have hSd : S ^ d = rootBase Z H hdH χ ρ z := by
    rw [hSdef, smul_pow, ← map_pow, ← map_pow, hincl, hH, rootBase, normalizedAction, inv_pow,
      ← Units.val_pow_eq_pow_val, ← map_pow]
    rfl
  rw [locallyCharacterAction_apply, ← eq_unipotentRoot hd _ hS hSd, hSdef, smul_smul,
    mul_inv_cancel₀ (Units.ne_zero _), one_smul]

/-- Every representation of `Z ⊔ H` that is locally-`χ` on `Z` is the extension of its
restriction to `H` (Kaplan–Lapid–Zou Lemma 3.4 (1), on objects). -/
theorem eq_locallyCharacterExtension_restriction (π : Representation k ↥(Z ⊔ H) V)
    (hπ : IsLocallyCharacter π (Subgroup.inclusion le_sup_left) χ) :
    π = locallyCharacterExtension Z H hZH hZZ hd hdH χ (π.comp (Subgroup.inclusion le_sup_right))
      (locallyCharacterCompatible_of_isLocallyCharacter π hπ) :=
  eq_locallyCharacterExtension Z H hZH hZZ hd hdH χ _ _ π (fun _ => rfl) hπ

/-- The extension does not depend on the exponent `d`. -/
theorem locallyCharacterExtension_eq_of_exponent {d' : ℕ} (hd' : d' ≠ 0)
    (hdH' : ∀ z : Z, (z : G) ^ d' ∈ H) :
    locallyCharacterExtension Z H hZH hZZ hd' hdH' χ ρ hρ =
      locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ :=
  eq_locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ _
    (locallyCharacterExtension_inclusion_right Z H hZH hZZ hd' hdH' χ ρ hρ)
    (isLocallyCharacter_locallyCharacterExtension Z H hZH hZZ hd' hdH' χ ρ hρ)

/-- When `Z ∩ H` acts through `χ`, the extension is the extension by the character `χ`. -/
theorem centralCharacterExtension_eq_locallyCharacterExtension
    (hω : CentralCharacterCompatible Z H χ ρ) :
    centralCharacterExtension Z H hZH χ ρ hω =
      locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ
        (LocallyCharacterCompatible.of_centralCharacterCompatible hω) :=
  eq_locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ _ _
    (centralCharacterExtension_inclusion_right Z H hZH χ ρ hω) fun v =>
      ⟨1, fun z => by
        rw [pow_one, LinearMap.sub_apply, centralCharacterExtension_inclusion_left,
          Module.algebraMap_end_apply, sub_self]⟩

end Extension

section Morphisms

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G)) (hZZ : Z ≤ Subgroup.centralizer (Z : Set G))
  {k : Type uk} [Field k] [CharZero k] {V : Type uV} [AddCommGroup V] [Module k V]
  {W : Type uW} [AddCommGroup W] [Module k W]
  {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)
  (χ : Z →* kˣ) (ρ : Representation k H V) (hρ : LocallyCharacterCompatible Z H χ ρ)
  (ρ' : Representation k H W) (hρ' : LocallyCharacterCompatible Z H χ ρ')

/-- An intertwining map of `ρ` and `ρ'` intertwines their extensions: the restriction functor
is full (Kaplan–Lapid–Zou, proof of Lemma 3.4 (1)). -/
def locallyCharacterExtensionMap (f : ρ.IntertwiningMap ρ') :
    (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ).IntertwiningMap
      (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ' hρ') :=
  commutingExtensionMap Z H hZH _ ρ _ _ ρ' _ f fun z v => by
    rw [locallyCharacterAction_apply, locallyCharacterAction_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul]
    congr 1
    refine unipotentRoot_naturality d _ _ f.toLinearMap ?_ v
    ext w
    change rootBase Z H hdH χ ρ' z (f w) = f (rootBase Z H hdH χ ρ z w)
    rw [rootBase, rootBase, normalizedAction, normalizedAction, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul, f.isIntertwining]

/-- An intertwining map of the extensions intertwines `ρ` and `ρ'`. -/
def locallyCharacterRestrictionMap
    (f : (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ).IntertwiningMap
      (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ' hρ')) : ρ.IntertwiningMap ρ' :=
  commutingRestrictionMap Z H hZH _ ρ _ _ ρ' _ f

@[simp]
theorem locallyCharacterExtensionMap_apply (f : ρ.IntertwiningMap ρ') (v : V) :
    locallyCharacterExtensionMap Z H hZH hZZ hd hdH χ ρ hρ ρ' hρ' f v = f v := rfl

@[simp]
theorem locallyCharacterRestrictionMap_apply
    (f : (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ).IntertwiningMap
      (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ' hρ')) (v : V) :
    locallyCharacterRestrictionMap Z H hZH hZZ hd hdH χ ρ hρ ρ' hρ' f v = f v := rfl

/-- Kaplan–Lapid–Zou Lemma 3.4 (1), on morphisms: restriction to `H` is a bijection from the
intertwining maps of the extensions onto the intertwining maps of `ρ` and `ρ'`. -/
def locallyCharacterHomEquiv :
    (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ).IntertwiningMap
      (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ' hρ') ≃ ρ.IntertwiningMap ρ' where
  toFun := locallyCharacterRestrictionMap Z H hZH hZZ hd hdH χ ρ hρ ρ' hρ'
  invFun := locallyCharacterExtensionMap Z H hZH hZZ hd hdH χ ρ hρ ρ' hρ'
  left_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

end Morphisms

section Twist

variable {G : Type uG} [Group G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G)) (hZZ : Z ≤ Subgroup.centralizer (Z : Set G))
  {k : Type uk} [Field k] [CharZero k] {V : Type uV} [AddCommGroup V] [Module k V]
  {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)
  (χ χ' : Z →* kˣ) (hχ : ∀ z : Z, (z : G) ∈ H → χ' z = χ z)
  (ρ : Representation k H V) (hρ : LocallyCharacterCompatible Z H χ ρ)

/-- Kaplan–Lapid–Zou Lemma 3.4 (2): for a second character `χ'` agreeing with `χ` on `Z ∩ H`,
`τ[χ'] = τ[χ] · μ` with `μ(z h) = χ'(z) χ(z)⁻¹`. -/
theorem locallyCharacterExtension_twist (z : Z) (h : H) :
    locallyCharacterExtension Z H hZH hZZ hd hdH χ' ρ (hρ.congr hχ)
        (commutingProductHom Z H hZH (z, h)) =
      ((χ' z : k) * (χ z : k)⁻¹) •
        locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ (commutingProductHom Z H hZH (z, h)) := by
  have hbase : rootBase Z H hdH χ' ρ z = rootBase Z H hdH χ ρ z := by
    rw [rootBase, rootBase, normalizedAction, normalizedAction, hχ _ (hdH z)]
  rw [locallyCharacterExtension_product, locallyCharacterExtension_product,
    unipotentRoot_congr _ (isLocallyUnipotent_rootBase Z H hdH χ ρ hρ z) hbase, smul_mul_assoc,
    smul_mul_assoc, smul_smul, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]

end Twist

section Smooth

variable {G : Type uG} [Group G] [TopologicalSpace G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G)) (hZZ : Z ≤ Subgroup.centralizer (Z : Set G))
  {k : Type uk} [Field k] [CharZero k] {V : Type uV} [AddCommGroup V] [Module k V]
  {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)
  (χ : Z →* kˣ) (ρ : Representation k H V) (hρ : LocallyCharacterCompatible Z H χ ρ)

/-- For an open subgroup `H`, the extension of a smooth representation is smooth. -/
theorem isSmooth_locallyCharacterExtension (hH : IsOpen (H : Set G)) (hρs : IsSmooth ρ) :
    IsSmooth (locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ) :=
  isSmooth_commutingExtension Z H hZH _ ρ _ hH hρs

end Smooth

section Genuine

variable {G : Type uG} [Group G] [TopologicalSpace G] (Z H : Subgroup G)
  (hZH : Z ≤ Subgroup.centralizer (H : Set G)) (hZZ : Z ≤ Subgroup.centralizer (Z : Set G))
  {d : ℕ} (hd : d ≠ 0) (hdH : ∀ z : Z, (z : G) ^ d ∈ H)
  {A : Type uA} [CommGroup A] (ι : A →* G) (hι : ∀ a, ι a ∈ H) (ε : FaithfulCoefficientCharacter A)

/-- The genuine smooth extension to `Z ⊔ H` of a genuine smooth representation of an open
subgroup `H` that is locally-`χ` on `Z ∩ H`. -/
def genuineLocallyCharacterExtension (hH : IsOpen (H : Set G)) (χ : Z →* ℂˣ)
    (τ : GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict H hι) ε)
    (hτ : LocallyCharacterCompatible Z H χ τ.obj.representation) :
    GenuineSmoothRep.{uA, uG, uV} (ι.codRestrict (Z ⊔ H) (fun a => le_sup_right (a := Z) (hι a))) ε :=
  ⟨SmoothRep.of (locallyCharacterExtension Z H hZH hZZ hd hdH χ τ.obj.representation hτ)
      (isSmooth_locallyCharacterExtension Z H hZH hZZ hd hdH χ τ.obj.representation hτ hH
        τ.obj.isSmooth),
    fun a v => by
      change locallyCharacterExtension Z H hZH hZZ hd hdH χ τ.obj.representation hτ
        (Subgroup.inclusion le_sup_right (ι.codRestrict H hι a)) v = _
      rw [locallyCharacterExtension_inclusion_right]
      exact τ.property a v⟩

end Genuine

end Langlands.KazhdanPatterson

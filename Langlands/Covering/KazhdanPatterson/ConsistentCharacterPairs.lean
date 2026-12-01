import Langlands.Covering.KazhdanPatterson.CentralCharacterExtension
import Langlands.Covering.KazhdanPatterson.SpecialPairCompatibility

/-!
# Consistent pairs of characters

Kaplan–Lapid–Zou, Lemma 3.13, and the first statement of Lemma 3.14 (5), for abstract groups and
all homomorphisms to `ℂˣ`. Let `A₂ ≤ A₁`, `B₂ ≤ B₁` and `D` be subgroups of a group `G` with every
element of `A₁` commuting with every element of `B₁` and `A₁ B₂ = A₂ B₁ = D`, and let `ψ₂`, `χ₂`
be consistent characters of `A₂` and `B₂`. Then the consistent pairs `(ψ₁, χ₁)` of extensions of
`ψ₂` to `A₁` and of `χ₂` to `B₁` are in bijection with the extensions of `ψ₂ χ₂` to `D`; if
moreover `A₁ ∩ B₂ = A₂ ∩ B₁`, they form the graph of a bijection between the extensions of `ψ₂`
and those of `χ₂`. For nested special pairs `(H, N₂) ≤ (H, N₁)` this applies to
`A_i = N_i ∩ H`, `B_i = N_i ∩ Z(G)` and `D = Z(N₁)`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG

section ProductCharacter

variable {G : Type uG} [Group G] {A B : Subgroup G}

/-- Kaplan–Lapid–Zou, §3.4: characters `ψ` of `A` and `χ` of `B` are consistent if they agree
on `A ∩ B`. -/
def CharactersConsistent (ψ : A →* ℂˣ) (χ : B →* ℂˣ) : Prop :=
  ψ.comp (inclusion (inf_le_left : A ⊓ B ≤ A)) = χ.comp (inclusion (inf_le_right : A ⊓ B ≤ B))

theorem charactersConsistent_iff (ψ : A →* ℂˣ) (χ : B →* ℂˣ) :
    CharactersConsistent ψ χ ↔ ∀ (x : G) (hA : x ∈ A) (hB : x ∈ B), ψ ⟨x, hA⟩ = χ ⟨x, hB⟩ :=
  ⟨fun h x hA hB => DFunLike.congr_fun h ⟨x, hA, hB⟩,
    fun h => MonoidHom.ext fun x => h x x.2.1 x.2.2⟩

variable (hAB : A ≤ centralizer (B : Set G))

/-- Kaplan–Lapid–Zou, §3.4: for subgroups `A`, `B` such that every element of `A` commutes with
every element of `B`, and consistent characters `ψ` of `A` and `χ` of `B`, the character `ψ χ` of
`AB = A ⊔ B`, `a b ↦ ψ a χ b`. -/
def supCharacter (ψ : A →* ℂˣ) (χ : B →* ℂˣ) (hψχ : CharactersConsistent ψ χ) :
    (A ⊔ B : Subgroup G) →* ℂˣ :=
  (commutingProductHom A B hAB).liftOfSurjective (commutingProductHom_surjective A B hAB)
    ⟨ψ.coprod χ, by
      rintro ⟨a, b⟩ hp
      rw [MonoidHom.mem_ker] at hp ⊢
      have h1 : (a : G) * b = 1 := congrArg Subtype.val hp
      have ha : (a : G) ∈ B := by
        rw [eq_inv_of_mul_eq_one_left h1]
        exact B.inv_mem b.2
      have hcons : ψ a = χ ⟨a, ha⟩ := (charactersConsistent_iff ψ χ).mp hψχ a a.2 ha
      have hab : (⟨a, ha⟩ : B) * b = 1 := Subtype.ext h1
      rw [MonoidHom.coprod_apply, hcons, ← map_mul, hab, map_one]⟩

variable {hAB}
variable {ψ : A →* ℂˣ} {χ : B →* ℂˣ} (hψχ : CharactersConsistent ψ χ)

/-- `ψ χ` takes `a b` to `ψ a χ b`. -/
theorem supCharacter_apply_commutingProductHom (p : A × B) :
    supCharacter hAB ψ χ hψχ (commutingProductHom A B hAB p) = ψ p.1 * χ p.2 :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ p

theorem supCharacter_apply_of_mem_left (x : (A ⊔ B : Subgroup G)) (hx : (x : G) ∈ A) :
    supCharacter hAB ψ χ hψχ x = ψ ⟨x, hx⟩ := by
  have e : x = commutingProductHom A B hAB (⟨x, hx⟩, 1) := Subtype.ext (mul_one _).symm
  calc supCharacter hAB ψ χ hψχ x
        = supCharacter hAB ψ χ hψχ (commutingProductHom A B hAB (⟨x, hx⟩, 1)) := congrArg _ e
    _ = ψ ⟨x, hx⟩ := by rw [supCharacter_apply_commutingProductHom, map_one, mul_one]

theorem supCharacter_apply_of_mem_right (x : (A ⊔ B : Subgroup G)) (hx : (x : G) ∈ B) :
    supCharacter hAB ψ χ hψχ x = χ ⟨x, hx⟩ := by
  have e : x = commutingProductHom A B hAB (1, ⟨x, hx⟩) := Subtype.ext (one_mul _).symm
  calc supCharacter hAB ψ χ hψχ x
        = supCharacter hAB ψ χ hψχ (commutingProductHom A B hAB (1, ⟨x, hx⟩)) := congrArg _ e
    _ = χ ⟨x, hx⟩ := by rw [supCharacter_apply_commutingProductHom, map_one, one_mul]

/-- For commuting subgroups `A`, `B` and consistent characters `ψ`, `χ`, the character `ψ χ`
extends `ψ`. -/
theorem supCharacter_comp_inclusion_left :
    (supCharacter hAB ψ χ hψχ).comp (inclusion le_sup_left) = ψ :=
  MonoidHom.ext fun a => supCharacter_apply_of_mem_left hψχ _ a.2

/-- For commuting subgroups `A`, `B` and consistent characters `ψ`, `χ`, the character `ψ χ`
extends `χ`. -/
theorem supCharacter_comp_inclusion_right :
    (supCharacter hAB ψ χ hψχ).comp (inclusion le_sup_right) = χ :=
  MonoidHom.ext fun b => supCharacter_apply_of_mem_right hψχ _ b.2

variable (hAB) in
include hAB in
/-- For subgroups `A`, `B` such that every element of `A` commutes with every element of `B`,
a character of `AB = A ⊔ B` is determined by its restrictions to `A` and `B`. -/
theorem sup_character_ext {θ θ' : (A ⊔ B : Subgroup G) →* ℂˣ}
    (hA : ∀ a : A, θ (inclusion le_sup_left a) = θ' (inclusion le_sup_left a))
    (hB : ∀ b : B, θ (inclusion le_sup_right b) = θ' (inclusion le_sup_right b)) : θ = θ' := by
  ext x
  obtain ⟨⟨a, b⟩, rfl⟩ := commutingProductHom_surjective A B hAB x
  rw [commutingProductHom_eq_mul, map_mul, map_mul, hA, hB]

end ProductCharacter

section Extensions

variable {G : Type uG} [Group G]

/-- The characters of `K'` extending a character `ψ` of a subgroup `K ≤ K'`. -/
def characterExtensions {K K' : Subgroup G} (hK : K ≤ K') (ψ : K →* ℂˣ) : Set (K' →* ℂˣ) :=
  {ψ' | ψ'.comp (inclusion hK) = ψ}

theorem mem_characterExtensions_iff {K K' : Subgroup G} (hK : K ≤ K') (ψ : K →* ℂˣ)
    (ψ' : K' →* ℂˣ) :
    ψ' ∈ characterExtensions hK ψ ↔ ∀ (x : G) (hx : x ∈ K), ψ' ⟨x, hK hx⟩ = ψ ⟨x, hx⟩ :=
  ⟨fun h x hx => DFunLike.congr_fun h ⟨x, hx⟩, fun h => MonoidHom.ext fun x => h x x.2⟩

end Extensions

section ConsistentPairs

variable {G : Type uG} [Group G] {A₁ A₂ B₁ B₂ D : Subgroup G}
  (hA : A₂ ≤ A₁) (hB : B₂ ≤ B₁) (hAB : A₁ ≤ centralizer (B₁ : Set G))
  (hD₁ : A₁ ⊔ B₂ = D) (hD₂ : A₂ ⊔ B₁ = D) (hI : A₁ ⊓ B₂ = A₂ ⊓ B₁)
  {ψ₂ : A₂ →* ℂˣ} {χ₂ : B₂ →* ℂˣ} (hψχ₂ : CharactersConsistent ψ₂ χ₂)

include hB hAB in
/-- If `B₂ ≤ B₁` and `A₁` commutes with `B₁`, then `A₁` commutes with `B₂`. -/
theorem le_centralizer_of_le_right : A₁ ≤ centralizer (B₂ : Set G) :=
  hAB.trans (centralizer_le fun _ hx => hB hx)

include hA hAB in
/-- If `A₂ ≤ A₁` and `A₁` commutes with `B₁`, then `A₂` commutes with `B₁`. -/
theorem le_centralizer_of_le_left : A₂ ≤ centralizer (B₁ : Set G) :=
  hA.trans hAB

include hD₁ hD₂ in
/-- If `A₁ B₂ = A₂ B₁ = D`, then `B₁ ≤ A₁ B₂`. -/
theorem right_le_sup_left_right : B₁ ≤ A₁ ⊔ B₂ := by
  rw [hD₁, ← hD₂]
  exact le_sup_right

include hD₁ hD₂ in
/-- If `A₁ B₂ = A₂ B₁ = D`, then `A₁ ≤ A₂ B₁`. -/
theorem left_le_sup_left_right : A₁ ≤ A₂ ⊔ B₁ := by
  rw [hD₂, ← hD₁]
  exact le_sup_left

include hA hI hψχ₂ in
/-- If `A₂ ≤ A₁`, `A₁ ∩ B₂ = A₂ ∩ B₁` and `ψ₂`, `χ₂` are consistent, then every extension of
`ψ₂` to `A₁` is consistent with `χ₂` (as `A₁ ∩ B₂ ≤ A₂`). -/
theorem charactersConsistent_of_mem_left {ψ₁ : A₁ →* ℂˣ}
    (hψ₁ : ψ₁ ∈ characterExtensions hA ψ₂) : CharactersConsistent ψ₁ χ₂ := by
  refine (charactersConsistent_iff _ _).mpr fun x hx₁ hx₂ => ?_
  have hx : x ∈ A₂ ⊓ B₁ := hI ▸ (⟨hx₁, hx₂⟩ : x ∈ A₁ ⊓ B₂)
  rw [(mem_characterExtensions_iff hA ψ₂ ψ₁).mp hψ₁ x hx.1]
  exact (charactersConsistent_iff _ _).mp hψχ₂ x hx.1 hx₂

include hB hI hψχ₂ in
/-- If `B₂ ≤ B₁`, `A₁ ∩ B₂ = A₂ ∩ B₁` and `ψ₂`, `χ₂` are consistent, then every extension of
`χ₂` to `B₁` is consistent with `ψ₂` (as `A₂ ∩ B₁ ≤ B₂`). -/
theorem charactersConsistent_of_mem_right {χ₁ : B₁ →* ℂˣ}
    (hχ₁ : χ₁ ∈ characterExtensions hB χ₂) : CharactersConsistent ψ₂ χ₁ := by
  refine (charactersConsistent_iff _ _).mpr fun x hx₁ hx₂ => ?_
  have hx : x ∈ A₁ ⊓ B₂ := hI.symm ▸ (⟨hx₁, hx₂⟩ : x ∈ A₂ ⊓ B₁)
  rw [(mem_characterExtensions_iff hB χ₂ χ₁).mp hχ₁ x hx.2]
  exact (charactersConsistent_iff _ _).mp hψχ₂ x hx₁ hx.2

/-- Under the hypotheses of Kaplan–Lapid–Zou, Lemma 3.13 (`A₂ ≤ A₁`, `B₂ ≤ B₁`, `A₁` commuting
with `B₁`, `A₁ B₂ = A₂ B₁ = D`, `A₁ ∩ B₂ = A₂ ∩ B₁`, `ψ₂` consistent with `χ₂`): for an
extension `ψ₁` of `ψ₂` to `A₁`, the restriction to `B₁ ≤ D` of the character `ψ₁ χ₂` of
`A₁ B₂ = D`, an extension of `χ₂` to `B₁`. (Derived construction; the source gives no proof of
Lemma 3.13.) -/
def consistentPartnerRight (ψ₁ : characterExtensions hA ψ₂) : characterExtensions hB χ₂ :=
  ⟨(supCharacter (le_centralizer_of_le_right hB hAB) ψ₁.1 χ₂
      (charactersConsistent_of_mem_left hA hI hψχ₂ ψ₁.2)).comp
      (inclusion (right_le_sup_left_right hD₁ hD₂)),
    (mem_characterExtensions_iff _ _ _).mpr fun x hx =>
      supCharacter_apply_of_mem_right (charactersConsistent_of_mem_left hA hI hψχ₂ ψ₁.2)
        ⟨x, _⟩ hx⟩

theorem consistentPartnerRight_apply (ψ₁ : characterExtensions hA ψ₂) (b : B₁) :
    (consistentPartnerRight hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁).1 b =
      supCharacter (le_centralizer_of_le_right hB hAB) ψ₁.1 χ₂
        (charactersConsistent_of_mem_left hA hI hψχ₂ ψ₁.2)
        (inclusion (right_le_sup_left_right hD₁ hD₂) b) := rfl

/-- Under the hypotheses of Kaplan–Lapid–Zou, Lemma 3.13 (`A₂ ≤ A₁`, `B₂ ≤ B₁`, `A₁` commuting
with `B₁`, `A₁ B₂ = A₂ B₁ = D`, `A₁ ∩ B₂ = A₂ ∩ B₁`, `ψ₂` consistent with `χ₂`): for an
extension `χ₁` of `χ₂` to `B₁`, the restriction to `A₁ ≤ D` of the character `ψ₂ χ₁` of
`A₂ B₁ = D`, an extension of `ψ₂` to `A₁`. (Derived construction; the source gives no proof of
Lemma 3.13.) -/
def consistentPartnerLeft (χ₁ : characterExtensions hB χ₂) : characterExtensions hA ψ₂ :=
  ⟨(supCharacter (le_centralizer_of_le_left hA hAB) ψ₂ χ₁.1
      (charactersConsistent_of_mem_right hB hI hψχ₂ χ₁.2)).comp
      (inclusion (left_le_sup_left_right hD₁ hD₂)),
    (mem_characterExtensions_iff _ _ _).mpr fun x hx =>
      supCharacter_apply_of_mem_left (charactersConsistent_of_mem_right hB hI hψχ₂ χ₁.2)
        ⟨x, _⟩ hx⟩

theorem consistentPartnerLeft_apply (χ₁ : characterExtensions hB χ₂) (a : A₁) :
    (consistentPartnerLeft hA hB hAB hD₁ hD₂ hI hψχ₂ χ₁).1 a =
      supCharacter (le_centralizer_of_le_left hA hAB) ψ₂ χ₁.1
        (charactersConsistent_of_mem_right hB hI hψχ₂ χ₁.2)
        (inclusion (left_le_sup_left_right hD₁ hD₂) a) := rfl

/-- Under the hypotheses of Kaplan–Lapid–Zou, Lemma 3.13: an extension `χ₁` of `χ₂` to `B₁` is
consistent with an extension `ψ₁` of `ψ₂` to `A₁` exactly when it is
`consistentPartnerRight ψ₁`. -/
theorem charactersConsistent_iff_consistentPartnerRight_eq (ψ₁ : characterExtensions hA ψ₂)
    (χ₁ : characterExtensions hB χ₂) :
    CharactersConsistent ψ₁.1 χ₁.1 ↔
      consistentPartnerRight hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁ = χ₁ := by
  rw [charactersConsistent_iff]
  constructor
  · intro h
    refine Subtype.ext (MonoidHom.ext fun b => ?_)
    obtain ⟨⟨a, b₂⟩, hab⟩ := commutingProductHom_surjective _ _ (le_centralizer_of_le_right hB hAB)
      (inclusion (right_le_sup_left_right hD₁ hD₂) b)
    have hab' : (a : G) * b₂ = b := congrArg Subtype.val hab
    have haB : (a : G) ∈ B₁ := by
      have : (a : G) = b * (b₂ : G)⁻¹ := eq_mul_inv_of_mul_eq hab'
      rw [this]
      exact B₁.mul_mem b.2 (B₁.inv_mem (hB b₂.2))
    rw [consistentPartnerRight_apply, ← hab, supCharacter_apply_commutingProductHom, h a a.2 haB,
      ← (mem_characterExtensions_iff hB χ₂ χ₁.1).mp χ₁.2 b₂ b₂.2, ← map_mul]
    exact congrArg χ₁.1 (Subtype.ext hab')
  · rintro rfl x hA₁ hB₁
    rw [consistentPartnerRight_apply]
    exact (supCharacter_apply_of_mem_left _
      (inclusion (right_le_sup_left_right hD₁ hD₂) ⟨x, hB₁⟩) hA₁).symm

/-- Under the hypotheses of Kaplan–Lapid–Zou, Lemma 3.13: an extension `ψ₁` of `ψ₂` to `A₁` is
consistent with an extension `χ₁` of `χ₂` to `B₁` exactly when it is
`consistentPartnerLeft χ₁`. -/
theorem charactersConsistent_iff_consistentPartnerLeft_eq (ψ₁ : characterExtensions hA ψ₂)
    (χ₁ : characterExtensions hB χ₂) :
    CharactersConsistent ψ₁.1 χ₁.1 ↔
      consistentPartnerLeft hA hB hAB hD₁ hD₂ hI hψχ₂ χ₁ = ψ₁ := by
  rw [charactersConsistent_iff]
  constructor
  · intro h
    refine Subtype.ext (MonoidHom.ext fun a => ?_)
    obtain ⟨⟨a₂, b⟩, hab⟩ := commutingProductHom_surjective _ _ (le_centralizer_of_le_left hA hAB)
      (inclusion (left_le_sup_left_right hD₁ hD₂) a)
    have hab' : (a₂ : G) * b = a := congrArg Subtype.val hab
    have hbA : (b : G) ∈ A₁ := by
      have : (b : G) = (a₂ : G)⁻¹ * a := eq_inv_mul_of_mul_eq hab'
      rw [this]
      exact A₁.mul_mem (A₁.inv_mem (hA a₂.2)) a.2
    rw [consistentPartnerLeft_apply, ← hab, supCharacter_apply_commutingProductHom, ← h b hbA b.2,
      ← (mem_characterExtensions_iff hA ψ₂ ψ₁.1).mp ψ₁.2 a₂ a₂.2, ← map_mul]
    exact congrArg ψ₁.1 (Subtype.ext hab')
  · rintro rfl x hA₁ hB₁
    rw [consistentPartnerLeft_apply]
    exact supCharacter_apply_of_mem_right _
      (inclusion (left_le_sup_left_right hD₁ hD₂) ⟨x, hA₁⟩) hB₁

/-- Kaplan–Lapid–Zou, Lemma 3.13 (2): if `A₂ ≤ A₁`, `B₂ ≤ B₁`, every element of `A₁` commutes
with every element of `B₁`, `A₁ B₂ = A₂ B₁ = D`, `A₁ ∩ B₂ = A₂ ∩ B₁` and `ψ₂`, `χ₂` are
consistent characters of `A₂`, `B₂`, then the consistent pairs `(ψ₁, χ₁)` of extensions of `ψ₂`
to `A₁` and of `χ₂` to `B₁` form the graph of this bijection between the two sets of extensions
(`charactersConsistent_iff_consistentPartnerEquiv`). -/
def consistentPartnerEquiv : characterExtensions hA ψ₂ ≃ characterExtensions hB χ₂ where
  toFun := consistentPartnerRight hA hB hAB hD₁ hD₂ hI hψχ₂
  invFun := consistentPartnerLeft hA hB hAB hD₁ hD₂ hI hψχ₂
  left_inv ψ₁ :=
    (charactersConsistent_iff_consistentPartnerLeft_eq hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁ _).mp
      ((charactersConsistent_iff_consistentPartnerRight_eq hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁ _).mpr
        rfl)
  right_inv χ₁ :=
    (charactersConsistent_iff_consistentPartnerRight_eq hA hB hAB hD₁ hD₂ hI hψχ₂ _ χ₁).mp
      ((charactersConsistent_iff_consistentPartnerLeft_eq hA hB hAB hD₁ hD₂ hI hψχ₂ _ χ₁).mpr
        rfl)

/-- Kaplan–Lapid–Zou, Lemma 3.13 (2), under the hypotheses of `consistentPartnerEquiv`: an
extension `ψ₁` of `ψ₂` and an extension `χ₁` of `χ₂` are consistent exactly when `χ₁` is the
image of `ψ₁` under `consistentPartnerEquiv`. -/
theorem charactersConsistent_iff_consistentPartnerEquiv (ψ₁ : characterExtensions hA ψ₂)
    (χ₁ : characterExtensions hB χ₂) :
    CharactersConsistent ψ₁.1 χ₁.1 ↔
      consistentPartnerEquiv hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁ = χ₁ :=
  charactersConsistent_iff_consistentPartnerRight_eq hA hB hAB hD₁ hD₂ hI hψχ₂ ψ₁ χ₁

include hB hD₂ in
/-- If `B₂ ≤ B₁` and `A₂ B₁ = D`, then `A₂ B₂ ≤ D`. -/
theorem sup_le_of_sup_eq : A₂ ⊔ B₂ ≤ D := hD₂ ▸ sup_le_sup_left hB A₂

include hB hD₁ in
/-- If `B₂ ≤ B₁` and `A₁ B₂ = D`, then `D ≤ A₁ B₁`. -/
theorem le_sup_of_sup_eq : D ≤ A₁ ⊔ B₁ := hD₁ ▸ sup_le_sup_left hB A₁

/-- Kaplan–Lapid–Zou, Lemma 3.13 (1): if `A₂ ≤ A₁`, `B₂ ≤ B₁`, every element of `A₁` commutes
with every element of `B₁`, `A₁ B₂ = A₂ B₁ = D` and `ψ₂`, `χ₂` are consistent characters of
`A₂`, `B₂`, then the consistent pairs `(ψ₁, χ₁)` of extensions of `ψ₂` to `A₁` and of `χ₂` to
`B₁` are in bijection with the extensions to `D` of the character `ψ₂ χ₂` of `A₂ B₂ ≤ D`. A pair
goes to the restriction of `ψ₁ χ₁` from `A₁ B₁` to `D`, and a character of `D` to its
restrictions to `A₁` and `B₁`. The hypothesis `A₁ ∩ B₂ = A₂ ∩ B₁` is not needed. -/
def consistentPairsEquiv :
    {p : characterExtensions hA ψ₂ × characterExtensions hB χ₂ //
        CharactersConsistent p.1.1 p.2.1} ≃
      characterExtensions (sup_le_of_sup_eq hB hD₂)
        (supCharacter (le_centralizer_of_le_right hB (le_centralizer_of_le_left hA hAB)) ψ₂ χ₂
          hψχ₂) where
  toFun p := ⟨(supCharacter hAB p.1.1.1 p.1.2.1 p.2).comp (inclusion (le_sup_of_sup_eq hB hD₁)),
    sup_character_ext (le_centralizer_of_le_right hB (le_centralizer_of_le_left hA hAB))
      (fun a => by
        have h₁ := supCharacter_apply_of_mem_left (hAB := hAB) p.2
          (inclusion (le_sup_of_sup_eq hB hD₁)
            (inclusion (sup_le_of_sup_eq hB hD₂) (inclusion le_sup_left a))) (hA a.2)
        have h₂ := supCharacter_apply_of_mem_left
          (hAB := le_centralizer_of_le_right hB (le_centralizer_of_le_left hA hAB)) hψχ₂
          (inclusion le_sup_left a) a.2
        simp only [MonoidHom.comp_apply]
        rw [h₁, h₂]
        exact (mem_characterExtensions_iff hA ψ₂ _).mp p.1.1.2 a a.2)
      (fun b => by
        have h₁ := supCharacter_apply_of_mem_right (hAB := hAB) p.2
          (inclusion (le_sup_of_sup_eq hB hD₁)
            (inclusion (sup_le_of_sup_eq hB hD₂) (inclusion le_sup_right b))) (hB b.2)
        have h₂ := supCharacter_apply_of_mem_right
          (hAB := le_centralizer_of_le_right hB (le_centralizer_of_le_left hA hAB)) hψχ₂
          (inclusion le_sup_right b) b.2
        simp only [MonoidHom.comp_apply]
        rw [h₁, h₂]
        exact (mem_characterExtensions_iff hB χ₂ _).mp p.1.2.2 b b.2)⟩
  invFun θ :=
    ⟨(⟨θ.1.comp (inclusion (hD₁ ▸ le_sup_left : A₁ ≤ D)),
        (mem_characterExtensions_iff _ _ _).mpr fun x hx => by
          have := DFunLike.congr_fun θ.2 ⟨x, (le_sup_left : A₂ ≤ A₂ ⊔ B₂) hx⟩
          change θ.1 ⟨x, _⟩ = _ at this ⊢
          rw [this, supCharacter_apply_of_mem_left]⟩,
      ⟨θ.1.comp (inclusion (hD₂ ▸ le_sup_right : B₁ ≤ D)),
        (mem_characterExtensions_iff _ _ _).mpr fun x hx => by
          have := DFunLike.congr_fun θ.2 ⟨x, (le_sup_right : B₂ ≤ A₂ ⊔ B₂) hx⟩
          change θ.1 ⟨x, _⟩ = _ at this ⊢
          rw [this, supCharacter_apply_of_mem_right]⟩),
      MonoidHom.ext fun _ => rfl⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (Subtype.ext (MonoidHom.ext fun a => ?_))
      (Subtype.ext (MonoidHom.ext fun b => ?_)))
    · exact supCharacter_apply_of_mem_left (hAB := hAB) p.2 _ a.2
    · exact supCharacter_apply_of_mem_right (hAB := hAB) p.2 _ b.2
  right_inv θ := by
    refine Subtype.ext (MonoidHom.ext fun x => ?_)
    obtain ⟨⟨a, b⟩, hab⟩ := commutingProductHom_surjective _ _ hAB
      (inclusion (le_sup_of_sup_eq hB hD₁) x)
    dsimp only
    rw [MonoidHom.comp_apply, ← hab, supCharacter_apply_commutingProductHom, MonoidHom.comp_apply,
      MonoidHom.comp_apply, ← map_mul]
    refine congrArg θ.1 (Subtype.ext ?_)
    have h := congrArg Subtype.val hab
    exact h

end ConsistentPairs

section SpecialPair

variable {G : Type uG} [Group G] {A H N₁ N₂ : Subgroup G}
  (h₁ : IsSpecialPair A H N₁) (h₂ : IsSpecialPair A H N₂) (hN : N₂ ≤ N₁)
  (hAc : A ≤ center G) [IsCyclic A] [Finite A]
  {ψ₂ : (H ⊓ N₂ : Subgroup G) →* ℂˣ} {χ₂ : (N₂ ⊓ center G : Subgroup G) →* ℂˣ}
  (hψχ₂ : CharactersConsistent ψ₂ χ₂)

/-- Every element of a subgroup `K` commutes with every element of `K' ∩ Z(G)`. -/
theorem le_centralizer_inf_center (K K' : Subgroup G) :
    K ≤ centralizer ((K' ⊓ center G : Subgroup G) : Set G) :=
  fun x _ => mem_centralizer_iff.mpr fun _ hy => (mem_center_iff.mp hy.2 x).symm

include hN in
/-- If `N₂ ≤ N₁`, then `(N₁ ∩ H) ∩ (N₂ ∩ Z(G)) = (N₂ ∩ H) ∩ (N₁ ∩ Z(G))`. -/
theorem inf_inf_center_eq_of_le :
    (H ⊓ N₁) ⊓ (N₂ ⊓ center G) = (H ⊓ N₂) ⊓ (N₁ ⊓ center G) := by
  ext x
  simp only [mem_inf]
  exact ⟨fun ⟨⟨h, _⟩, n, z⟩ => ⟨⟨h, n⟩, hN n, z⟩, fun ⟨⟨h, n⟩, _, z⟩ => ⟨⟨h, hN n⟩, n, z⟩⟩

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (2), first equality, in the order `(N₁ ∩ H)(N₂ ∩ Z(G))`:
for special pairs `(H, N₁)`, `(H, N₂)` with kernel `A` central, finite and cyclic and
`N₂ ≤ N₁`, `Z(N₁) = (N₁ ∩ H)(N₂ ∩ Z(G))`. -/
theorem sup_inf_center_eq_center_of_le :
    (H ⊓ N₁) ⊔ (N₂ ⊓ center G) = (center N₁).map N₁.subtype := by
  rw [sup_comm, h₁.center_eq_sup_inf_of_le h₂ hN hAc]

include h₁ h₂ hN hAc in
/-- Kaplan–Lapid–Zou, Lemma 3.14 (2), second equality, in the order `(N₂ ∩ H)(N₁ ∩ Z(G))`:
for special pairs `(H, N₁)`, `(H, N₂)` with kernel `A` central, finite and cyclic and
`N₂ ≤ N₁`, `Z(N₁) = (N₂ ∩ H)(N₁ ∩ Z(G))`. -/
theorem inf_sup_inf_center_eq_center_of_le :
    (H ⊓ N₂) ⊔ (N₁ ⊓ center G) = (center N₁).map N₁.subtype := by
  rw [sup_comm, h₁.center_eq_inf_sup_of_le h₂ hN hAc]

/-- Kaplan–Lapid–Zou, Lemma 3.14 (5), first statement: let `(H, N₁)` and `(H, N₂)` be special
pairs with kernel `A` such that `N₂ ≤ N₁`, with `A` central, finite and cyclic, and let `ψ₂`,
`χ₂` be consistent characters of `N₂ ∩ H` and `N₂ ∩ Z(G)`. Then the consistent pairs `(ψ₁, χ₁)`
of extensions of `ψ₂` to `N₁ ∩ H` and of `χ₂` to `N₁ ∩ Z(G)` form the graph of this bijection
between the two sets of extensions (`charactersConsistent_iff_specialPairPartnerEquiv`). -/
def specialPairPartnerEquiv :
    characterExtensions (inf_le_inf_left H hN) ψ₂ ≃
      characterExtensions (inf_le_inf_right (center G) hN) χ₂ :=
  consistentPartnerEquiv (inf_le_inf_left H hN) (inf_le_inf_right (center G) hN)
    (le_centralizer_inf_center (H ⊓ N₁) N₁) (sup_inf_center_eq_center_of_le h₁ h₂ hN hAc)
    (inf_sup_inf_center_eq_center_of_le h₁ h₂ hN hAc) (inf_inf_center_eq_of_le hN) hψχ₂

/-- Kaplan–Lapid–Zou, Lemma 3.14 (5), under the hypotheses of `specialPairPartnerEquiv`: an
extension `ψ₁` of `ψ₂` and an extension `χ₁` of `χ₂` are consistent exactly when `χ₁` is the
image of `ψ₁` under `specialPairPartnerEquiv`. -/
theorem charactersConsistent_iff_specialPairPartnerEquiv
    (ψ₁ : characterExtensions (inf_le_inf_left H hN) ψ₂)
    (χ₁ : characterExtensions (inf_le_inf_right (center G) hN) χ₂) :
    CharactersConsistent ψ₁.1 χ₁.1 ↔ specialPairPartnerEquiv h₁ h₂ hN hAc hψχ₂ ψ₁ = χ₁ :=
  charactersConsistent_iff_consistentPartnerEquiv _ _ _ _ _ _ hψχ₂ ψ₁ χ₁

/-- Kaplan–Lapid–Zou, Lemma 3.14 (5), parenthetical statement: let `(H, N₁)` and `(H, N₂)` be
special pairs with kernel `A` such that `N₂ ≤ N₁`, with `A` central, finite and cyclic, and let
`ψ₂`, `χ₂` be consistent characters of `N₂ ∩ H` and `N₂ ∩ Z(G)`. Then the consistent pairs
`(ψ₁, χ₁)` of extensions of `ψ₂` to `N₁ ∩ H` and of `χ₂` to `N₁ ∩ Z(G)` are in bijection with
the extensions to `Z(N₁)` of the character `ψ₂ χ₂` of `(N₂ ∩ H)(N₂ ∩ Z(G))`. -/
def specialPairConsistentPairsEquiv :
    {p : characterExtensions (inf_le_inf_left H hN) ψ₂ ×
          characterExtensions (inf_le_inf_right (center G) hN) χ₂ //
        CharactersConsistent p.1.1 p.2.1} ≃
      characterExtensions
        (sup_le_of_sup_eq (inf_le_inf_right (center G) hN)
          (inf_sup_inf_center_eq_center_of_le h₁ h₂ hN hAc))
        (supCharacter (le_centralizer_of_le_right (inf_le_inf_right (center G) hN)
          (le_centralizer_of_le_left (inf_le_inf_left H hN)
            (le_centralizer_inf_center (H ⊓ N₁) N₁)))
          ψ₂ χ₂ hψχ₂) :=
  consistentPairsEquiv (inf_le_inf_left H hN) (inf_le_inf_right (center G) hN)
    (le_centralizer_inf_center (H ⊓ N₁) N₁) (sup_inf_center_eq_center_of_le h₁ h₂ hN hAc)
    (inf_sup_inf_center_eq_center_of_le h₁ h₂ hN hAc) hψχ₂

end SpecialPair

end Langlands.KazhdanPatterson

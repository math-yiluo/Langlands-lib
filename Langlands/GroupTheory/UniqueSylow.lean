import Mathlib.GroupTheory.Sylow

/-!
# Groups with a unique Sylow `p`-subgroup

A group has a unique Sylow `p`-subgroup exactly when some (equivalently every) Sylow `p`-subgroup
is normal (`Sylow.normal_of_subsingleton`, `Sylow.unique_of_normal`). This module shows that this
class of groups is closed under the operations used for monodromy groups of finite covers: groups
admitting an injective homomorphism into such a group (in particular subgroups), binary products,
and, for finite groups and `p` prime or zero, quotients (surjective images). It combines these
into the form used for images of a group acting on several sets: if `f₁` and `f₂` have finite
codomains and images with a unique Sylow `p`-subgroup, then so does the image of every
homomorphism `f` whose kernel contains `ker f₁ ⊓ ker f₂`.

For `p = 0` every group is a `0`-group (`g ^ 0 ^ 1 = 1`), so its only Sylow `0`-subgroup is `⊤`.
-/

namespace Langlands.GroupTheory

variable {p : ℕ}

/-- In a group with a unique Sylow `p`-subgroup `P`, every `p`-subgroup is contained in `P`. -/
theorem le_sylow_of_subsingleton {G : Type*} [Group G] [Subsingleton (Sylow p G)] (P : Sylow p G)
    {Q : Subgroup G} (hQ : IsPGroup p Q) : Q ≤ P := by
  obtain ⟨P', hP'⟩ := hQ.exists_le_sylow
  rwa [Subsingleton.elim P' P] at hP'

/-- Two Sylow `p`-subgroups contained in a common `p`-subgroup are equal. -/
theorem sylow_eq_of_le_isPGroup {G : Type*} [Group G] {Q Q' : Sylow p G} {N : Subgroup G}
    (hN : IsPGroup p N) (hQ : (Q : Subgroup G) ≤ N) (hQ' : (Q' : Subgroup G) ≤ N) : Q = Q' :=
  Sylow.ext ((Q.3 hN hQ).symm.trans (Q'.3 hN hQ'))

/-- A group admitting an injective homomorphism into a group with a unique Sylow `p`-subgroup has
a unique Sylow `p`-subgroup. -/
theorem subsingleton_sylow_of_injective {G H : Type*} [Group G] [Group H] [Subsingleton (Sylow p G)]
    (f : H →* G) (hf : Function.Injective f) : Subsingleton (Sylow p H) := by
  refine ⟨fun Q Q' => ?_⟩
  obtain ⟨P, hP⟩ := (Q.2.map f).exists_le_sylow
  have hP' : (Q' : Subgroup H).map f ≤ P := le_sylow_of_subsingleton P (Q'.2.map f)
  have hsup : IsPGroup p ((Q ⊔ Q' : Subgroup H).map f) :=
    P.2.to_le (by rw [Subgroup.map_sup]; exact sup_le hP hP')
  have h : IsPGroup p (Q ⊔ Q' : Subgroup H) :=
    hsup.of_equiv ((Q ⊔ Q' : Subgroup H).equivMapOfInjective f hf).symm
  exact sylow_eq_of_le_isPGroup h le_sup_left le_sup_right

/-- A subgroup of a group with a unique Sylow `p`-subgroup has a unique Sylow `p`-subgroup. -/
theorem subsingleton_sylow_subgroup {G : Type*} [Group G] [Subsingleton (Sylow p G)]
    (K : Subgroup G) : Subsingleton (Sylow p K) :=
  subsingleton_sylow_of_injective K.subtype K.subtype_injective

/-- A product of two groups with a unique Sylow `p`-subgroup has a unique Sylow `p`-subgroup: the
product of the two Sylow subgroups contains every `p`-subgroup. -/
theorem subsingleton_sylow_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Subsingleton (Sylow p G₁)]
    [Subsingleton (Sylow p G₂)] : Subsingleton (Sylow p (G₁ × G₂)) := by
  obtain ⟨P₁⟩ : Nonempty (Sylow p G₁) := inferInstance
  obtain ⟨P₂⟩ : Nonempty (Sylow p G₂) := inferInstance
  have hN : IsPGroup p ((P₁ : Subgroup G₁).prod (P₂ : Subgroup G₂)) := by
    rintro ⟨g, hg₁, hg₂⟩
    obtain ⟨a, ha⟩ := P₁.2 ⟨g.1, hg₁⟩
    obtain ⟨b, hb⟩ := P₂.2 ⟨g.2, hg₂⟩
    refine ⟨a + b, Subtype.ext (Prod.ext ?_ ?_)⟩
    · have ha' : g.1 ^ p ^ a = 1 := congrArg Subtype.val ha
      change g.1 ^ p ^ (a + b) = 1
      rw [pow_add, pow_mul, ha', one_pow]
    · have hb' : g.2 ^ p ^ b = 1 := congrArg Subtype.val hb
      change g.2 ^ p ^ (a + b) = 1
      rw [pow_add, mul_comm, pow_mul, hb', one_pow]
  have hle (Q : Sylow p (G₁ × G₂)) :
      (Q : Subgroup (G₁ × G₂)) ≤ (P₁ : Subgroup G₁).prod (P₂ : Subgroup G₂) := fun x hx =>
    ⟨le_sylow_of_subsingleton P₁ (Q.2.map (MonoidHom.fst G₁ G₂)) ⟨x, hx, rfl⟩,
      le_sylow_of_subsingleton P₂ (Q.2.map (MonoidHom.snd G₁ G₂)) ⟨x, hx, rfl⟩⟩
  exact ⟨fun Q Q' => sylow_eq_of_le_isPGroup hN (hle Q) (hle Q')⟩

/-- Every group is a `0`-group, so `⊤` is its only Sylow `0`-subgroup. -/
theorem subsingleton_sylow_zero (G : Type*) [Group G] : Subsingleton (Sylow 0 G) := by
  have h : IsPGroup 0 (⊤ : Subgroup G) := fun g => ⟨1, by simp⟩
  exact ⟨fun Q Q' => sylow_eq_of_le_isPGroup h le_top le_top⟩

/-- A surjective image of a finite group with a unique Sylow `p`-subgroup, `p` prime or zero, has a
unique Sylow `p`-subgroup: for `p` prime every Sylow subgroup of the image is the image of a
Sylow subgroup (`Sylow.mapSurjective_surjective`). -/
theorem subsingleton_sylow_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    [Subsingleton (Sylow p G)] (hp : p.Prime ∨ p = 0) (f : G →* H) (hf : Function.Surjective f) :
    Subsingleton (Sylow p H) := by
  rcases hp with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    refine ⟨fun Q Q' => ?_⟩
    obtain ⟨P, rfl⟩ := Sylow.mapSurjective_surjective hf p Q
    obtain ⟨P', rfl⟩ := Sylow.mapSurjective_surjective hf p Q'
    rw [Subsingleton.elim P P']
  · exact subsingleton_sylow_zero H

/-- A group isomorphic to a group with a unique Sylow `p`-subgroup has a unique Sylow
`p`-subgroup. -/
theorem subsingleton_sylow_of_mulEquiv {G H : Type*} [Group G] [Group H] [Subsingleton (Sylow p G)]
    (e : H ≃* G) : Subsingleton (Sylow p H) :=
  subsingleton_sylow_of_injective e.toMonoidHom e.injective

/-- **Images with a unique Sylow subgroup.** Let `p` be prime or zero and let `f₁ : G →* H₁`,
`f₂ : G →* H₂` be homomorphisms into finite groups whose images have a unique Sylow
`p`-subgroup. Then the image of every homomorphism `f : G →* H` whose kernel contains
`ker f₁ ⊓ ker f₂` has a unique Sylow `p`-subgroup: it is a quotient of the image of
`G → H₁ × H₂`, a subgroup of the product of the two images. -/
theorem subsingleton_sylow_range_of_ker_le {G H H₁ H₂ : Type*} [Group G] [Group H] [Group H₁]
    [Group H₂] [Finite H₁] [Finite H₂] (hp : p.Prime ∨ p = 0) (f : G →* H) (f₁ : G →* H₁)
    (f₂ : G →* H₂) [Subsingleton (Sylow p f₁.range)] [Subsingleton (Sylow p f₂.range)]
    (hker : f₁.ker ⊓ f₂.ker ≤ f.ker) : Subsingleton (Sylow p f.range) := by
  let φ : G →* f₁.range × f₂.range := f₁.rangeRestrict.prod f₂.rangeRestrict
  have : Subsingleton (Sylow p (f₁.range × f₂.range)) := subsingleton_sylow_prod
  have : Subsingleton (Sylow p φ.range) := subsingleton_sylow_subgroup φ.range
  have : Subsingleton (Sylow p (G ⧸ φ.ker)) :=
    subsingleton_sylow_of_mulEquiv (QuotientGroup.quotientKerEquivRange φ)
  have : Finite (G ⧸ φ.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv
  have hle : φ.ker ≤ f.ker := by
    rw [MonoidHom.ker_prod, MonoidHom.ker_rangeRestrict, MonoidHom.ker_rangeRestrict]
    exact hker
  have : Subsingleton (Sylow p (G ⧸ f.ker)) :=
    subsingleton_sylow_of_surjective hp (QuotientGroup.map _ _ (MonoidHom.id G) hle)
      (fun x => QuotientGroup.induction_on x fun g => ⟨QuotientGroup.mk g, rfl⟩)
  exact subsingleton_sylow_of_mulEquiv (QuotientGroup.quotientKerEquivRange f).symm

end Langlands.GroupTheory

import Langlands.Covering.KazhdanPatterson.LagrangianCharacterIndependence
import Langlands.Representation.Twist.Coinduction
import Langlands.Representation.Twist.AlgebraProof
import Langlands.Representation.Induction.InnerLeviTransport

/-! # Lagrangian induction under conjugation and twisting

Kaplan–Lapid–Zou, Proposition 3.10 (5) and (6), on objects. Let `(H, N)` be a special pair with
kernel `A` in a group `G`, `L ≤ N` a Lagrangian subgroup of `N`, `θ` a character of `L` and `τ`
a representation of `H` that is locally-`θ` on `L ∩ H`.

* Conjugation (part (5)): for `L` and `H` normal in `G` and `g ∈ G`, the conjugate
  `τ^g : x ↦ τ (g⁻¹ x g)` is locally-`θ^g` on `L ∩ H` for `θ^g : y ↦ θ (g⁻¹ y g)`, and
  `Ind_{LH}^G τ^g[θ^g] ≅ Ind_{LH}^G τ[θ]`.
* Twisting (part (6), (3.14)): for every character `ω` of `G`,
  `Ind_{LH}^G (τ ω|_H)[θ ω|_L] ≅ (Ind_{LH}^G τ[θ]) ω`. This is an algebraic generalization of
  (3.14): the source takes `ω` to be the pullback of a character of the base group of the cover,
  that is, a character of `G` trivial on `A`. If `A ≤ L` is central, finite and cyclic,
  `θ` is injective on `A` and `ω` is trivial on `H` (hence on `A`) and on `Z(N)`, then
  `(Ind_{LH}^G τ[θ]) ω ≅ Ind_{LH}^G τ[θ]`, and `π ω ≅ π` for every representation `π` of `G`
  that is locally-`χ` on `Z_N(G)` for the restriction `χ` of `θ`; hence `π ω` depends up to
  isomorphism only on the values of `ω` on `H` and on `Z(N)`, for any two characters `ω`, `ω'`
  of `G`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup

universe uG uV

section Twisting

variable {k : Type*} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]

/-- `c • X - (a c) = c • (X - a)` in `End V`. -/
theorem smul_sub_algebraMap_mul (X : Module.End k V) (a c : k) :
    c • X - algebraMap k (Module.End k V) (a * c) =
      c • (X - algebraMap k (Module.End k V) a) := by
  rw [smul_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul,
    mul_comm]

/-- Twisting by a character `ω` multiplies the character of a locally-`χ` representation by
`ω ∘ j`. -/
theorem IsLocallyCharacter.twist {K Y : Type*} [Group K] [Group Y] {π : Representation k K V}
    {j : Y →* K} {χ : Y →* kˣ} (hπ : IsLocallyCharacter π j χ) (ω : K →* kˣ) :
    IsLocallyCharacter (Langlands.twist ω π) j (χ * ω.comp j) := fun v => by
  obtain ⟨m, hm⟩ := hπ v
  refine ⟨m, fun y => ?_⟩
  change (((ω (j y) : k) • π (j y) -
    algebraMap k (Module.End k V) ((χ y : k) * (ω (j y) : k))) ^ m) v = 0
  rw [smul_sub_algebraMap_mul, smul_pow, LinearMap.smul_apply, hm y, smul_zero]

/-- Twisting by a character `ω` of `G` multiplies the character `χ` of `Z` by `ω|_Z`, for
representations of `H` that are locally-`χ` on `Z ∩ H`. -/
theorem LocallyCharacterCompatible.twist {G : Type uG} [Group G] {Z H : Subgroup G}
    {χ : Z →* kˣ} {ρ : Representation k H V} (hρ : LocallyCharacterCompatible Z H χ ρ)
    (ω : G →* kˣ) :
    LocallyCharacterCompatible Z H (χ * ω.comp Z.subtype)
      (Langlands.twist (ω.comp H.subtype) ρ) := fun v => by
  obtain ⟨m, hm⟩ := hρ v
  refine ⟨m, fun z hz => ?_⟩
  change (((ω z : k) • ρ ⟨z, hz⟩ -
    algebraMap k (Module.End k V) ((χ z : k) * (ω z : k))) ^ m) v = 0
  rw [smul_sub_algebraMap_mul, smul_pow, LinearMap.smul_apply, hm z hz, smul_zero]

end Twisting

section LagrangianTwist

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ω : G →* ℂˣ)

/-- A representation of `LH` that restricts to `τ` on `H` and is locally-`θ` on `L` is the
Lagrangian extension `τ[θ]`. -/
theorem eq_lagrangianExtension (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) (π : Representation ℂ (L ⊔ H : Subgroup G) V)
    (hH : ∀ x : H, π (Subgroup.inclusion le_sup_right x) = τ x)
    (hπ : IsLocallyCharacter π (Subgroup.inclusion le_sup_left) θ) :
    π = lagrangianExtension h hLN hLag θ τ hτ :=
  eq_locallyCharacterExtension L H (h.le_centralizer_of_le hLN)
    (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
    (fun z => h.pow_index_mem z) θ τ hτ π hH hπ

/-- Twisting `τ` and `θ` together by a character `ω` of `G` twists the Lagrangian extension:
`(τ ω|_H)[θ ω|_L] = τ[θ] ω|_{LH}`. -/
theorem lagrangianExtension_twist (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    lagrangianExtension h hLN hLag (θ * ω.comp L.subtype) (twist (ω.comp H.subtype) τ)
        (hτ.twist ω) =
      twist (ω.comp (L ⊔ H).subtype) (lagrangianExtension h hLN hLag θ τ hτ) := by
  have hω : (ω.comp (L ⊔ H).subtype).comp (Subgroup.inclusion (le_sup_left : L ≤ L ⊔ H)) =
      ω.comp L.subtype :=
    MonoidHom.ext fun _ => rfl
  have hπ := (isLocallyCharacter_lagrangianExtension h hLN hLag θ τ hτ).twist
    (ω.comp (L ⊔ H).subtype)
  rw [hω] at hπ
  refine (eq_lagrangianExtension h hLN hLag (θ * ω.comp L.subtype) (twist (ω.comp H.subtype) τ)
    (hτ.twist ω) _ (fun x => ?_) hπ).symm
  change (ω x : ℂ) • lagrangianExtension h hLN hLag θ τ hτ (Subgroup.inclusion le_sup_right x) =
    (ω x : ℂ) • τ x
  rw [lagrangianExtension_inclusion_right]

/-- An algebraic generalization of Kaplan–Lapid–Zou, Proposition 3.10 (6), (3.14): for every
character `ω` of `G`, `Ind_{LH}^G (τ ω|_H)[θ ω|_L] ≅ (Ind_{LH}^G τ[θ]) ω`. The source states this
for `ω` pulled back from a character of the base group of the cover, that is, for `ω` trivial
on `A`; then `θ ω|_L` agrees with `θ` on `A`. -/
def lagrangianInductionTwistEquiv (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    (lagrangianInduction h hLN hLag (θ * ω.comp L.subtype) (twist (ω.comp H.subtype) τ)
        (hτ.twist ω)).Equiv
      (twist ω (lagrangianInduction h hLN hLag θ τ hτ)) :=
  (Clifford.coindEquivOfEquiv _
      (equivOfRepresentationEq (lagrangianExtension_twist h hLN hLag θ ω τ hτ))).trans
    (coindTwistEquiv (L ⊔ H).subtype ω (lagrangianExtension h hLN hLag θ τ hτ))

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
  (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (6): if the character `ω` of `G` is trivial on `H` and on
`Z(N)`, then `(Ind_{LH}^G τ[θ]) ω ≅ Ind_{LH}^G τ[θ]`, for `A ≤ L` central, finite and cyclic and
`θ` injective on `A`. Such an `ω` is trivial on `A ≤ H`, as in the source, where `ω` comes from
the base group. -/
def twistLagrangianInductionEquiv (hωH : ∀ x ∈ H, ω x = 1)
    (hωN : ∀ z ∈ N, z ∈ centralizer (N : Set G) → ω z = 1) (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    (twist ω (lagrangianInduction h hLN hLag θ τ hτ)).Equiv
      (lagrangianInduction h hLN hLag θ τ hτ) :=
  have hθθ' : ∀ z : L, (z : G) ∈ centralizer (N : Set G) →
      (θ * ω.comp L.subtype) z = θ z := fun z hz => by
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      hωN z (hLN z.2) hz, mul_one]
  have hτω : twist (ω.comp H.subtype) τ = τ := by
    have : ω.comp H.subtype = 1 := MonoidHom.ext fun x => hωH x x.2
    rw [this, twist_one]
  (lagrangianInductionTwistEquiv h hLN hLag θ ω τ hτ).symm.trans
    ((lagrangianInductionEquivOfEquiv h hLN hLag (θ * ω.comp L.subtype) (hτ.twist ω)
        (h.locallyCharacterCompatible_of_eqOn hLN θ _ hθθ' hτ)
        (equivOfRepresentationEq hτω)).trans
      (lagrangianInductionEquivOfEqOn h hLN hLag θ _ hAL hθ hAc hθθ' τ hτ).symm)

include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (6): for a representation `π` of `G` that is locally-`χ`
on `Z_N(G) = N ∩ Z(G)` for the restriction `χ` of `θ`, and a character `ω` of `G` trivial on
`H` and on `Z(N)`, `π ω ≅ π`; here `A ≤ L` is central, finite and cyclic and `θ` is injective
on `A`. -/
def twistEquivOfIsLocallyCharacter (hωH : ∀ x ∈ H, ω x = 1)
    (hωN : ∀ z ∈ N, z ∈ centralizer (N : Set G) → ω z = 1) (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv π :=
  have e := lagrangianInductionRestrictionEquiv h hLN hLag θ hAL hθ hAc π hπ
  (twistEquiv ω e).trans
    ((twistLagrangianInductionEquiv h hLN hLag θ ω hAL hθ hAc hωH hωN _
      (locallyCharacterCompatible_lagrangianRestriction h hLN hLag θ π)).trans e.symm)

include hAc hθ in
/-- Kaplan–Lapid–Zou, Proposition 3.10 (6): for a representation `π` of `G` that is locally-`χ`
on `Z_N(G) = N ∩ Z(G)` for the restriction `χ` of `θ`, the twist `π ω` depends up to
isomorphism only on the values of `ω` on `H` and on `Z(N)`; here `A ≤ L` is central, finite and
cyclic and `θ` is injective on `A`. The characters `ω`, `ω'` of `G` are arbitrary (the source
takes pullbacks of characters of the base group); they agree on `A ≤ H`. -/
def twistEquivTwistOfEqOn (ω' : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = ω' x)
    (hωN : ∀ z ∈ N, z ∈ centralizer (N : Set G) → ω z = ω' z) (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv (twist ω' π) :=
  have hω : twist ω π = twist ω' (twist (ω'⁻¹ * ω) π) := by
    rw [twist_twist]
    congr 1
    ext x
    simp
  have hω1 : ∀ x : G, ω x = ω' x → (ω'⁻¹ * ω) x = 1 := fun x hx => by
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hx, inv_mul_cancel]
  (equivOfRepresentationEq hω).trans
    (twistEquiv ω' (twistEquivOfIsLocallyCharacter h hLN hLag θ (ω'⁻¹ * ω) hAL hθ hAc
      (fun x hx => hω1 x (hωH x hx)) (fun z hz hz' => hω1 z (hωN z hz hz')) π hπ))

end LagrangianTwist

section LagrangianConjugation

/-- Membership in a normal subgroup is invariant under `x ↦ g⁻¹ x g`. -/
theorem mem_iff_conj_symm_mem {G : Type uG} [Group G] {K : Subgroup G} [hK : K.Normal]
    (g x : G) : x ∈ K ↔ (MulAut.conj g).symm x ∈ K := by
  rw [MulAut.conj_symm_apply]
  constructor
  · intro hx
    simpa using hK.conj_mem x hx g⁻¹
  · intro hx
    simpa [mul_assoc] using hK.conj_mem _ hx g

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) [L.Normal] [H.Normal]
  (θ : L →* ℂˣ) {V : Type uV} [AddCommGroup V] [Module ℂ V] (g : G)

/-- For `L` and `H` normal in `G`, the conjugate `τ^g : x ↦ τ (g⁻¹ x g)` of a representation of
`H` that is locally-`θ` on `L ∩ H` is locally-`θ^g` there, for
`θ^g = conjCharacter θ g⁻¹ : y ↦ θ (g⁻¹ y g)`. -/
theorem LocallyCharacterCompatible.conj {τ : Representation ℂ H V}
    (hτ : LocallyCharacterCompatible L H θ τ) :
    LocallyCharacterCompatible L H (conjCharacter θ g⁻¹)
      (τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) := fun v => by
  obtain ⟨m, hm⟩ := hτ v
  refine ⟨m, fun z hz => ?_⟩
  have hz' : ((MulAut.conjNormal g⁻¹ z : L) : G) ∈ H := by
    rw [MulAut.conjNormal_apply]
    exact ‹H.Normal›.conj_mem _ hz _
  have e : (MulAut.conjNormal g⁻¹ ⟨(z : G), hz⟩ : H) = ⟨_, hz'⟩ :=
    Subtype.ext (by simp only [MulAut.conjNormal_apply])
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, conjCharacter_apply]
  exact hm _ hz'

/-- Conjugating `τ` and `θ` by `g` conjugates the Lagrangian extension:
`τ^g[θ^g] = τ[θ]^g` on `LH`. -/
theorem lagrangianExtension_conj (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    lagrangianExtension h hLN hLag (conjCharacter θ g⁻¹)
        (τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) (hτ.conj θ g) =
      (lagrangianExtension h hLN hLag θ τ hτ).comp
        (Clifford.restrictAut (MulAut.conj g).symm (mem_iff_conj_symm_mem (K := L ⊔ H) g)) := by
  refine (eq_locallyCharacterExtension L H _ _ _ _ _ _ _ _ (fun x => ?_) (fun v => ?_)).symm
  · have e : Clifford.restrictAut (MulAut.conj g).symm (mem_iff_conj_symm_mem (K := L ⊔ H) g)
        (Subgroup.inclusion le_sup_right x) =
        Subgroup.inclusion le_sup_right (MulAut.conjNormal g⁻¹ x) :=
      Subtype.ext (by simp [Clifford.restrictAut, MulAut.conj_symm_apply])
    rw [MonoidHom.comp_apply, e, lagrangianExtension_inclusion_right]
    rfl
  · obtain ⟨m, hm⟩ := isLocallyCharacter_lagrangianExtension h hLN hLag θ τ hτ v
    refine ⟨m, fun y => ?_⟩
    have e : Clifford.restrictAut (MulAut.conj g).symm (mem_iff_conj_symm_mem (K := L ⊔ H) g)
        (Subgroup.inclusion le_sup_left y) =
        Subgroup.inclusion le_sup_left (MulAut.conjNormal g⁻¹ y) :=
      Subtype.ext (by simp [Clifford.restrictAut, MulAut.conj_symm_apply])
    rw [MonoidHom.comp_apply, e, conjCharacter_apply]
    exact hm _

/-- Kaplan–Lapid–Zou, Proposition 3.10 (5): for `L` and `H` normal in `G` and `g ∈ G`,
`Ind_{LH}^G τ^g[θ^g] ≅ Ind_{LH}^G τ[θ]`, where `τ^g : x ↦ τ (g⁻¹ x g)` and
`θ^g : y ↦ θ (g⁻¹ y g)`. -/
def lagrangianInductionConjEquiv (τ : Representation ℂ H V)
    (hτ : LocallyCharacterCompatible L H θ τ) :
    (lagrangianInduction h hLN hLag (conjCharacter θ g⁻¹)
        (τ.comp (MulAut.conjNormal g⁻¹).toMonoidHom) (hτ.conj θ g)).Equiv
      (lagrangianInduction h hLN hLag θ τ hτ) :=
  ((Clifford.coindEquivOfEquiv _
      (equivOfRepresentationEq (lagrangianExtension_conj h hLN hLag θ g τ hτ))).trans
    (Clifford.coindCompEquiv _ (MulAut.conj g).symm (mem_iff_conj_symm_mem (K := L ⊔ H) g)).symm).trans
    (innerPullbackEquiv _ g)

end LagrangianConjugation

end Langlands.KazhdanPatterson

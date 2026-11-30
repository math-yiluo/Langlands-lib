import Langlands.Covering.KazhdanPatterson.LagrangianInduction

/-! # Independence of the Lagrangian induction of the character

Kaplan–Lapid–Zou, proof of Proposition 3.10 (1). Let `(H, N)` be a special pair with kernel `A`
in a group `G`, and `L ≤ N` a Lagrangian subgroup of `N` containing `A`. For a character `θ` of
`L` injective on `A`, with `A` central, the characters of `L` that agree with `θ` on
`Z(N) = N ∩ Z_G(N)` are the conjugates of `θ` by elements of `N` (Lemma 3.6 (5) in this setting,
for `L` normal in `G`). If moreover `A` is finite and cyclic, the Lagrangian induction
`Ind_{LH}^G τ[θ]` of a representation `τ` of `H` that is locally-`θ` on `L ∩ H` does not depend,
up to isomorphism, on the choice of `θ` with given restriction to `Z(N)`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open Subgroup

universe uG uV uW

section Conjugation

variable {G : Type uG} [Group G] {L : Subgroup G} [L.Normal]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (ψ : L →* ℂˣ)

/-- Conjugating by `g⁻¹` and then by `g` gives back the character. -/
theorem conjCharacter_conjCharacter_inv (g : G) : conjCharacter (conjCharacter ψ g⁻¹) g = ψ := by
  rw [conjCharacter_conjCharacter, inv_mul_cancel]
  refine MonoidHom.ext fun y => ?_
  rw [conjCharacter_apply, map_one, MulAut.one_apply]

/-- `π g⁻¹` maps the part of `conjCharacter ψ g⁻¹ : y ↦ ψ (g⁻¹ * y * g)` back into the
`ψ`-part. -/
theorem apply_inv_mem_characterPart (g : G) {w : V}
    (hw : w ∈ characterPart π L.subtype (conjCharacter ψ g⁻¹)) :
    π g⁻¹ w ∈ characterPart π L.subtype ψ := by
  have := apply_mem_characterPart_conj π (conjCharacter ψ g⁻¹) g⁻¹ hw
  rwa [inv_inv, conjCharacter_conjCharacter_inv] at this

/-- For `ψ' = conjCharacter ψ g⁻¹`, `π g` is a linear isomorphism from the `ψ`-part onto the
`ψ'`-part. -/
def characterPartConjEquiv (ψ' : L →* ℂˣ) (g : G) (hψ' : conjCharacter ψ g⁻¹ = ψ') :
    characterPart π L.subtype ψ ≃ₗ[ℂ] characterPart π L.subtype ψ' where
  toFun v := ⟨π g (v : V), hψ' ▸ apply_mem_characterPart_conj π ψ g v.2⟩
  map_add' v w := Subtype.ext (map_add (π g) (v : V) (w : V))
  map_smul' c v := Subtype.ext (map_smul (π g) c (v : V))
  invFun w := ⟨π g⁻¹ (w : V), apply_inv_mem_characterPart π ψ g (hψ'.symm ▸ w.2)⟩
  left_inv v := Subtype.ext (by
    change π g⁻¹ (π g v) = v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
  right_inv w := Subtype.ext (by
    change π g (π g⁻¹ w) = w
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])

@[simp]
theorem characterPartConjEquiv_apply (ψ' : L →* ℂˣ) (g : G) (hψ' : conjCharacter ψ g⁻¹ = ψ')
    (v : characterPart π L.subtype ψ) :
    (characterPartConjEquiv π ψ ψ' g hψ' v : V) = π g v :=
  rfl

end Conjugation

section Lagrangian

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Conjugation by `g ∈ N` is an isomorphism of Lagrangian restrictions: `π g` maps `π^(θ)|_H`
onto `π^(θ')|_H` for `θ' = conjCharacter θ g⁻¹`. -/
def lagrangianRestrictionConjEquiv [L.Normal] (θ' : L →* ℂˣ) (g : G) (hg : g ∈ N)
    (hθ' : conjCharacter θ g⁻¹ = θ') (π : Representation ℂ G V) :
    (lagrangianRestriction h hLN hLag θ π).Equiv (lagrangianRestriction h hLN hLag θ' π) :=
  Representation.Equiv.mk (characterPartConjEquiv π θ θ' g hθ') fun x => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change π g (π (x : G) v) = π (x : G) (π g v)
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
      h.le_centralizer hg x x.2]

variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- An isomorphism `σ ≅ τ` of representations of `H` that are locally-`θ` on `L ∩ H` extends to
an isomorphism `σ[θ] ≅ τ[θ]` with the same underlying linear map. -/
def lagrangianExtensionEquiv {σ : Representation ℂ H V} {τ : Representation ℂ H W}
    (hσ : LocallyCharacterCompatible L H θ σ) (hτ : LocallyCharacterCompatible L H θ τ)
    (e : σ.Equiv τ) :
    (lagrangianExtension h hLN hLag θ σ hσ).Equiv (lagrangianExtension h hLN hLag θ τ hτ) :=
  Representation.Equiv.mk e.toLinearEquiv
    (locallyCharacterExtensionMap L H (h.le_centralizer_of_le hLN)
      (le_centralizer_self_of_isLagrangian hLN hLag) h.index_ne_zero
      (fun z => h.pow_index_mem z) θ σ hσ τ hτ e.toIntertwiningMap).isIntertwining'

/-- The Lagrangian induction of isomorphic representations are isomorphic. -/
def lagrangianInductionEquivOfEquiv {σ : Representation ℂ H V} {τ : Representation ℂ H W}
    (hσ : LocallyCharacterCompatible L H θ σ) (hτ : LocallyCharacterCompatible L H θ τ)
    (e : σ.Equiv τ) :
    (lagrangianInduction h hLN hLag θ σ hσ).Equiv (lagrangianInduction h hLN hLag θ τ hτ) :=
  Clifford.coindEquivOfEquiv _ (lagrangianExtensionEquiv h hLN hLag θ hσ hτ e)

variable (θ' : L →* ℂˣ)

include h hLN in
/-- Since `L ∩ H ≤ H ∩ N ≤ Z_G(N)`, if `θ'` agrees with `θ` on the elements of `L` that commute
with every element of `N`, then it agrees with `θ` on `L ∩ H`, and a representation of `H` that
is locally-`θ` on `L ∩ H` is locally-`θ'` there. -/
theorem IsSpecialPair.locallyCharacterCompatible_of_eqOn
    (hθθ' : ∀ z : L, (z : G) ∈ centralizer (N : Set G) → θ' z = θ z)
    {τ : Representation ℂ H V} (hτ : LocallyCharacterCompatible L H θ τ) :
    LocallyCharacterCompatible L H θ' τ := by
  intro v
  obtain ⟨m, hm⟩ := hτ v
  refine ⟨m, fun z hz => ?_⟩
  rw [hθθ' z (h.inf_le_centralizer_right ⟨hz, hLN z.2⟩)]
  exact hm z hz

variable (hAL : A ≤ L) (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))

include h hLN hLag hθ in
/-- Kaplan–Lapid–Zou, Lemma 3.6 (5), for a Lagrangian subgroup `L` of `N` in a special pair: for
`A ≤ L` central, `L` normal in `G` and `θ` injective on `A`, a character `θ'` of `L` agrees with
`θ` on `Z(N) = N ∩ Z_G(N)` exactly when it is a conjugate `y ↦ θ (n * y * n⁻¹)` of `θ` by an
element `n` of `N`. -/
theorem IsSpecialPair.exists_conjCharacter_eq_iff_of_isLagrangian [L.Normal]
    (hAc : A ≤ center G) :
    (∃ n ∈ N, conjCharacter θ n = θ') ↔
      ∀ z : L, (z : G) ∈ centralizer (N : Set G) → θ' z = θ z := by
  constructor
  · rintro ⟨n, hn, rfl⟩ z hz
    rw [conjCharacter_apply]
    congr 1
    apply Subtype.ext
    rw [MulAut.conjNormal_apply, hz n hn, mul_inv_cancel_right]
  · intro hθθ'
    have hcen : ∀ z : L, (z : G) ∈ center G → θ' z = θ z := fun z hz =>
      hθθ' z (Subgroup.center_le_centralizer _ hz)
    obtain ⟨g, hg⟩ := (h.exists_conjCharacter_eq_iff hAc hLN hAL θ hθ θ').mpr hcen
    have hgc : g ∈ centralizer (((center N).map N.subtype : Subgroup G) : Set G) := by
      rw [map_subtype_center]
      intro z hz
      have hzL : z ∈ L := mem_of_mem_center_of_isLagrangian hLag hz.1 fun n hn => hz.2 n hn
      have hc : ⁅g, z⁆ ∈ A := h.commutator_mem g z hz.1
      have h1 : θ' ⟨z, hzL⟩ = θ ⟨z, hzL⟩ := hθθ' ⟨z, hzL⟩ hz.2
      rw [← hg, conjCharacter_apply,
        conjNormal_eq_inclusion_mul (h.commutator_mem_of_le hLN) hAL, map_mul,
        mul_eq_right] at h1
      have h2 : (⟨⁅g, z⁆, hc⟩ : A) = 1 := hθ (by
        change θ (Subgroup.inclusion hAL _) = θ (Subgroup.inclusion hAL 1)
        rw [map_one, map_one]
        exact h1)
      have h3 : ⁅g, z⁆ = 1 := congrArg Subtype.val h2
      rw [commutatorElement_eq_one_iff_mul_comm] at h3
      exact h3.symm
    rw [h.centralizer_center_eq] at hgc
    have := h.normal
    obtain ⟨n, hn, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hgc
    refine ⟨n, hn, ?_⟩
    rw [← hg, ← conjCharacter_conjCharacter,
      conjCharacter_of_mem (h.le_centralizer_of_le hLN) (conjCharacter θ n) hy]

include hθ in
/-- A character `θ'` agreeing with `θ` on `Z(N)` is injective on `A ≤ L` when `θ` is and `A` is
central. -/
theorem injective_comp_inclusion_of_eqOn (hAc : A ≤ center G)
    (hθθ' : ∀ z : L, (z : G) ∈ centralizer (N : Set G) → θ' z = θ z) :
    Function.Injective (θ'.comp (Subgroup.inclusion hAL)) := by
  have he : θ'.comp (Subgroup.inclusion hAL) = θ.comp (Subgroup.inclusion hAL) :=
    MonoidHom.ext fun a => hθθ' _ (Subgroup.center_le_centralizer _ (hAc a.2))
  rw [he]
  exact hθ

variable (hAc : A ≤ center G) [IsCyclic A] [Finite A]

include hAc hθ in
/-- Kaplan–Lapid–Zou, proof of Proposition 3.10 (1): the Lagrangian induction does not depend on
the character `θ`. Let `A ≤ L` be central, finite and cyclic and `θ` injective on `A`. If `θ'`
agrees with `θ` on `Z(N)`, then `Ind_{LH}^G τ[θ] ≅ Ind_{LH}^G τ[θ']` for every representation `τ`
of `H` that is locally-`θ` on `L ∩ H`. -/
def lagrangianInductionEquivOfEqOn
    (hθθ' : ∀ z : L, (z : G) ∈ centralizer (N : Set G) → θ' z = θ z)
    (τ : Representation ℂ H V) (hτ : LocallyCharacterCompatible L H θ τ) :
    (lagrangianInduction h hLN hLag θ τ hτ).Equiv
      (lagrangianInduction h hLN hLag θ' τ
        (h.locallyCharacterCompatible_of_eqOn hLN θ θ' hθθ' hτ)) :=
  have := h.normal_of_le hLN hAL
  have hθ' := injective_comp_inclusion_of_eqOn θ θ' hAL hθ hAc hθθ'
  have hχ : θ'.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)) =
      θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)) :=
    MonoidHom.ext fun z => hθθ' _ (Subgroup.center_le_centralizer _ z.2.2)
  have hπ := isLocallyCharacter_lagrangianInduction h hLN hLag θ hAL hθ hAc τ hτ
  have hπ' : IsLocallyCharacter (lagrangianInduction h hLN hLag θ τ hτ) (N ⊓ center G).subtype
      (θ'.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag))) := hχ ▸ hπ
  have hex := (h.exists_conjCharacter_eq_iff_of_isLagrangian hLN hLag θ θ' hAL hθ hAc).mpr hθθ'
  (lagrangianInductionRestrictionEquiv h hLN hLag θ' hAL hθ' hAc _ hπ').trans
    (lagrangianInductionEquivOfEquiv h hLN hLag θ' _ _
      ((lagrangianRestrictionConjEquiv h hLN hLag θ θ' hex.choose⁻¹ (N.inv_mem hex.choose_spec.1)
        (by rw [inv_inv]; exact hex.choose_spec.2) _).symm.trans
        (lagrangianRestrictionInductionEquiv h hLN hLag θ hAL hθ τ hτ)))

end Lagrangian

end Langlands.KazhdanPatterson

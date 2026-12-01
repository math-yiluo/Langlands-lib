import Langlands.Covering.KazhdanPatterson.WellMatchedTransferProperties
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair

/-! # The transfer from a special pair to itself is a twist

Kaplan–Lapid–Zou, Remark 4.9, on objects, and its derived generalization to an arbitrary special
pair. Let `(H, N)` be a special pair in `G` with kernel `A`,
`L` a Lagrangian subgroup of `N` and `θ` a character of `L`. Let `ω` be a character of `G` that is
trivial on `H`. Then `θ` and `θ ω|_L` correspond under the identity of `H`, and if `A` is central,
finite and cyclic, `A ≤ L` and `θ` is injective on `A`, the transfer `wellMatchedTransfer` from
`(H, N)` to itself along the identity of `H` and the characters `θ`, `θ ω|_L` takes a
representation `π` that is locally `θ` on the central elements of `N` to a representation
isomorphic to `π ω`. The second part applies this to the special pair of
`isSpecialPair_determinantPowerPreimage` in the extension of a cocycle of `GL_r` with the
Kazhdan–Patterson torus law, which is the case of one block treated in Remark 4.9. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)

universe uF uA uG uV

section Abstract

variable {G : Type uG} [Group G] {A H N : Subgroup G} (h : IsSpecialPair A H N)
  {L : Subgroup G} (hLN : L ≤ N) (hLag : IsLagrangian (L.subgroupOf N)) (θ : L →* ℂˣ)
  (ω : G →* ℂˣ) (hωH : ∀ x ∈ H, ω x = 1)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

include hωH in
/-- If `ω` is trivial on `H`, then `θ` and `θ ω|_L` correspond under the identity of `H`. -/
theorem refl_congruous_mul_comp_subtype :
    ∀ (x : H) (hx₁ : (x : G) ∈ L) (hx₂ : ((MulEquiv.refl H x : H) : G) ∈ L),
      (θ * ω.comp L.subtype) ⟨MulEquiv.refl H x, hx₂⟩ = θ ⟨x, hx₁⟩ := by
  intro x hx₁ hx₂
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
  change θ ⟨x, hx₁⟩ * ω (x : G) = θ ⟨x, hx₁⟩
  rw [hωH x x.2, mul_one]

/-- The generalization of Kaplan–Lapid–Zou, Remark 4.9, on objects, to an arbitrary special pair,
derived from the uniqueness property `equivWellMatchedTransfer`: let `A` be central,
finite and cyclic, `A ≤ L`, `θ` injective on `A`, and `ω` a character of `G` trivial on `H`. Then
for a representation `π` of `G` that is locally `θ` on the central elements `N ∩ Z(G)` of `N`,
the transfer of `π` from `(H, N)` to itself along the identity of `H` and the characters `θ`,
`θ ω|_L` is isomorphic to `π ω`. -/
def twistEquivWellMatchedTransferRefl (hAL : A ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL))) (hAc : A ≤ center G)
    [IsCyclic A] [Finite A] (π : Representation ℂ G V)
    (hπ : IsLocallyCharacter π (N ⊓ center G).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv
      (wellMatchedTransfer h h hLN hLag θ hLN hLag (θ * ω.comp L.subtype) (MulEquiv.refl H)
        (fun _ => Iff.rfl) (refl_congruous_mul_comp_subtype θ ω hωH) π) :=
  have hωA : ∀ a ∈ A, ω a = 1 := fun a ha => hωH a (h.le_left ha)
  have hθω : Function.Injective ((θ * ω.comp L.subtype).comp (Subgroup.inclusion hAL)) := by
    have he : (θ * ω.comp L.subtype).comp (Subgroup.inclusion hAL) =
        θ.comp (Subgroup.inclusion hAL) := MonoidHom.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
        Subgroup.coe_inclusion, hωA a a.2, mul_one, MonoidHom.comp_apply]
    rw [he]
    exact hθ
  have hχ : (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag))) *
      ω.comp (N ⊓ center G).subtype =
      (θ * ω.comp L.subtype).comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)) :=
    MonoidHom.ext fun _ => rfl
  have hωH' : ω.comp H.subtype = 1 := MonoidHom.ext fun x => hωH x x.2
  equivWellMatchedTransfer h h hLN hLag θ hLN hLag (θ * ω.comp L.subtype) (MulEquiv.refl H)
    (fun _ => Iff.rfl) (refl_congruous_mul_comp_subtype θ ω hωH) hAL hθω hAc π (twist ω π)
    (hχ ▸ hπ.twist ω)
    ((lagrangianRestrictionTwistEquiv h hLN hLag θ ω π).trans
      (equivOfRepresentationEq (by
        rw [hωH', twist_one]
        exact MonoidHom.ext fun _ => rfl)))

end Abstract

section DeterminantPower

attribute [local instance] trivialCoefficientAction

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] (H : Fˣ →* Fˣ →* A) (c : ℤ)
  {r : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0) (hexp : ∀ a : A, a ^ e = 1)
  (hfin : (powMonoidHom e : Fˣ →* Fˣ).range.FiniteIndex)
  (hhil : ∀ x : Fˣ, (∀ y : Fˣ, (∃ u : Fˣ, u ^ e = y ^ r) → H x y = 1) →
    ∃ z u : Fˣ, x = z ^ r * u ^ e)
  {L : Subgroup σ.Extension} (hLN : L ≤ centerPreimage σ)
  (hLag : IsLagrangian (L.subgroupOf (centerPreimage σ))) (θ : L →* ℂˣ)
  (ω : σ.Extension →* ℂˣ) (hωH : ∀ x ∈ determinantPowerPreimage σ e, ω x = 1)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- Kaplan–Lapid–Zou, Remark 4.9, on objects, for the special pair of
`isSpecialPair_determinantPowerPreimage` (the case of one block, `β = (r)`). Let `σ` have the
Kazhdan–Patterson torus law for `H` and `c`, with `H` skew-symmetric, coefficients of exponent
dividing `e`, `e ≠ 0` in `F`, `hfin` and `hhil` as in that lemma, and let `A` be finite and cyclic.
Let `L ≤ centerPreimage σ` be Lagrangian, containing the coefficients, `θ` a character of `L`
injective on them, and `ω` a character of the extension trivial on `determinantPowerPreimage σ e`.
Then for a representation `π` that is locally `θ` on the central elements of `centerPreimage σ`,
the transfer of `π` from this special pair to itself along the identity and the characters `θ`,
`θ ω|_L` is isomorphic to `π ω`. -/
def twistEquivDeterminantPowerSelfTransfer [IsCyclic A] [Finite A] (hAL : (inl σ).range ≤ L)
    (hθ : Function.Injective (θ.comp (Subgroup.inclusion hAL)))
    (π : Representation ℂ σ.Extension V)
    (hπ : IsLocallyCharacter π (centerPreimage σ ⊓ center σ.Extension).subtype
      (θ.comp (Subgroup.inclusion (inf_center_le_of_isLagrangian hLag)))) :
    (twist ω π).Equiv
      (wellMatchedTransfer
        (isSpecialPair_determinantPowerPreimage H c σ hσ hskew e he hexp hfin hhil)
        (isSpecialPair_determinantPowerPreimage H c σ hσ hskew e he hexp hfin hhil) hLN hLag θ
        hLN hLag (θ * ω.comp L.subtype) (MulEquiv.refl _) (fun _ => Iff.rfl)
        (refl_congruous_mul_comp_subtype θ ω hωH) π) :=
  haveI : IsCyclic (inl σ).range :=
    isCyclic_of_surjective (inl σ).rangeRestrict (inl σ).rangeRestrict_surjective
  haveI : Finite (inl σ).range := Finite.of_surjective _ (inl σ).rangeRestrict_surjective
  twistEquivWellMatchedTransferRefl
    (isSpecialPair_determinantPowerPreimage H c σ hσ hskew e he hexp hfin hhil) hLN hLag θ ω hωH
    hAL hθ (fun _ ⟨a, ha⟩ => ha ▸ CentralTwoCocycle.inl_mem_center _ a) π hπ

end DeterminantPower

end Langlands.KazhdanPatterson

import Langlands.Stabilization.Geometric.Descent.ParameterBoundary
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Component groups at the start of the parameter sequence -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open Langlands.Endoscopy.LocalDuality Representation Multiplicative
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Elliptic.KerOneFiniteLevel Coefficient Langlands.Stabilization.Descent

variable {F X M : Type} [Field F] [AddCommGroup X] [AddCommGroup M]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
  (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
  [IsSmoothRep (centreRep ρ)] [IsSmoothRep (centreRep σ)]

theorem fixed_iff (b : centreRep ρ) : b ∈ (boundary (centreRep ρ)).ker ↔
    ∀ g x, asLin ρ b (ρ g x) = asLin ρ b x := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h g x
    have he := congrArg (fun a => val (centreRep ρ) a g⁻¹) h
    simp only [val_boundary, val_zero, sub_eq_zero] at he
    have e := congrArg (fun c => asLin ρ c x) he
    simpa only [asLin_act, inv_inv] using e
  · intro h
    apply Elliptic.KerOneFiniteLevel.cocycles_ext
    intro g
    rw [val_boundary, val_zero, sub_eq_zero]
    exact asLin_injective ρ (LinearMap.ext (h g⁻¹))

/-- Passage from additive cochain notation to the fixed complex points. -/
def fixedCharacter (b : (boundary (centreRep ρ)).ker) : fixedDual ρ :=
  ⟨(asLin ρ b.val).toAddMonoidHom.toMultiplicativeLeft,
    fun g x => congrArg Additive.toMul ((fixed_iff ρ b.val).mp b.property g x)⟩

/-- Projection of the degree-zero kernel to the components of the fixed centre. -/
def toComponents : (boundary (centreRep ρ)).ker →+ Additive (Components ρ) where
  toFun b := Additive.ofMul (component ρ (fixedCharacter ρ b))
  map_zero' := congrArg Additive.ofMul (map_one (component ρ))
  map_add' b c := congrArg Additive.ofMul
    (map_mul (component ρ) (fixedCharacter ρ b) (fixedCharacter ρ c))

theorem toComponents_surjective : Function.Surjective (toComponents ρ) := by
  intro c
  obtain ⟨χ, hχ⟩ := QuotientGroup.mk'_surjective
    (Subgroup.connectedComponentOfOne (fixedDual ρ)) c.toMul
  let b := ofLin ρ χ.val.toAdditiveRight.toIntLinearMap
  have hb : b ∈ (boundary (centreRep ρ)).ker :=
    (fixed_iff ρ b).mpr fun g x => congrArg Additive.ofMul (χ.property g x)
  exact ⟨⟨b, hb⟩, congrArg Additive.ofMul hχ⟩

/-- A test of the identity component directly on character representatives. -/
theorem component_zero_iff [Module.Finite ℤ X] (b : (boundary (centreRep ρ)).ker) :
    toComponents ρ b = 0 ↔ ∀ x, Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ →
      asLin ρ b.val x = 0 := by
  obtain ⟨_, _, e, he⟩ := componentDuality ρ
  change component ρ (fixedCharacter ρ b) = 1 ↔ _
  rw [← e.injective.eq_iff, map_one, he]
  constructor
  · intro h x hx
    exact congrArg (fun χ : Multiplicative (TorsionCoinvariants ρ) →* ℂˣ =>
      Additive.ofMul (χ (ofAdd ⟨Coinvariants.mk ρ x, hx⟩))) h
  · intro h
    apply MonoidHom.ext
    intro t
    change onCoinvariants ρ (fixedCharacter ρ b) (ofAdd t.toAdd.val) = 1
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ t.toAdd.val
    rw [← hx]
    exact congrArg Additive.toMul (h x (hx.symm ▸ t.toAdd.property))

variable (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x))
  (hs : Function.Surjective p)
  (ht : ∀ x, p x = 0 → Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _)

omit [IsSmoothRep (centreRep ρ)] [IsSmoothRep (centreRep σ)] in
include hs in
theorem dual_injective : Function.Injective (dualCharacterMap ρ σ p hp).hom := by
  intro b c h
  apply asLin_injective σ
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ := hs m
  exact congrArg (fun z => asLin ρ z x) h

omit [IsSmoothRep (centreRep ρ)] [IsSmoothRep (centreRep σ)] in
include hp hs ht in
/-- Every lift of torsion in coinvariants is torsion. -/
theorem lift_torsion (x : X) : Coinvariants.mk σ (p x) ∈ Submodule.torsion ℤ _ ↔
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ := by
  have hker : (Coinvariants.ker ρ).map p = Coinvariants.ker σ := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, y⟩, rfl⟩
      change p (ρ g y - y) ∈ Coinvariants.ker σ
      rw [map_sub, hp]
      exact Coinvariants.sub_mem_ker _ _
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, y⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hs y
      exact ⟨ρ g z - z, Coinvariants.sub_mem_ker _ _, by rw [map_sub, hp]⟩
  constructor
  · rintro ⟨n, hn⟩
    have h : p (n.val • x) ∈ (Coinvariants.ker ρ).map p := by
      rw [hker, ← Coinvariants.mk_eq_zero, map_smul, map_smul]
      exact hn
    obtain ⟨z, hz, he⟩ := h
    have h' := ht (n.val • x - z) (by rw [map_sub, he, sub_self])
    rw [map_sub, (Coinvariants.mk_eq_zero ρ).mpr hz, sub_zero, map_smul] at h'
    obtain ⟨m, hm⟩ := h'
    refine ⟨m * n, ?_⟩
    change (m.val * n.val) • Coinvariants.mk ρ x = 0
    rw [mul_smul]
    exact hm
  · rintro ⟨n, hn⟩
    have h : n.val • x ∈ Coinvariants.ker ρ := by
      rw [← Coinvariants.mk_eq_zero, map_smul]
      exact hn
    have he : p (n.val • x) ∈ Coinvariants.ker σ := hker ▸ Submodule.mem_map_of_mem h
    have e := (Coinvariants.mk_eq_zero σ).mpr he
    rw [map_smul, map_smul] at e
    exact ⟨n, e⟩

include hs ht in
/-- The identity component of the larger fixed centre is contained in the smaller centre. -/
theorem ker_le_inclusion [Module.Finite ℤ X] :
    (toComponents ρ).ker ≤ (fixedInclusion (dualCharacterMap ρ σ p hp)).range := by
  intro b hb
  have hk : LinearMap.ker p ≤ LinearMap.ker (asLin ρ b.val) := fun x hx =>
    (component_zero_iff ρ b).mp hb x (ht x hx)
  let l := p.liftOfSurjective hs ⟨asLin ρ b.val, hk⟩
  have he (x : X) : l (p x) = asLin ρ b.val x :=
    LinearMap.equivOfSurjective_apply hs hk (m := x)
  have hl : ofLin σ l ∈ (boundary (centreRep σ)).ker := by
    rw [fixed_iff]
    intro g m
    obtain ⟨x, rfl⟩ := hs m
    rw [asLin_ofLin, ← hp, he, he]
    exact (fixed_iff ρ b.val).mp b.property g x
  exact ⟨⟨ofLin σ l, hl⟩, Subtype.ext (asLin_injective ρ (LinearMap.ext he))⟩

include hs ht in
/-- The inverse image of that component is precisely the smaller identity component. -/
theorem ker_comp_inclusion [Module.Finite ℤ X] [Module.Finite ℤ M] :
    ((toComponents ρ).comp (fixedInclusion (dualCharacterMap ρ σ p hp))).ker =
      (toComponents σ).ker := by
  ext b
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker,
    component_zero_iff, component_zero_iff]
  constructor
  · intro h m hm
    obtain ⟨x, rfl⟩ := hs m
    exact h x ((lift_torsion ρ σ p hp hs ht x).mp hm)
  · intro h x hx
    exact h (p x) ((lift_torsion ρ σ p hp hs ht x).mpr hx)

private theorem index_formula {A B C D K : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup K]
    (i : A →+ B) (j : B →+ K) (q : A →+ C) (r : B →+ D)
    (hq : Function.Surjective q) (hr : Function.Surjective r)
    (h : j.ker = i.range) (hri : (r.comp i).ker = q.ker) (hrk : r.ker ≤ i.range) :
    Nat.card D = Nat.card j.range * Nat.card C := by
  let t := (QuotientAddGroup.mk' (r.comp i).range).comp r
  have ht : Function.Surjective t := (QuotientAddGroup.mk'_surjective _).comp hr
  have hk : t.ker = j.ker := by
    rw [h]
    ext b
    change ((r b : D) : D ⧸ (r.comp i).range) = 0 ↔ b ∈ i.range
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨a, ha⟩
      have hb : b - i a ∈ r.ker := by
        rw [AddMonoidHom.mem_ker, map_sub, ← AddMonoidHom.comp_apply, ha, sub_self]
      simpa only [sub_add_cancel] using i.range.add_mem (hrk hb) (show i a ∈ i.range from ⟨a, rfl⟩)
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (r.comp i).range,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective t ht).toEquiv, hk,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange j).toEquiv,
    ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (r.comp i)).toEquiv, hri,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hq).toEquiv]

include hs ht in
/-- The index in fixed points counts the quotient of component groups. -/
theorem component_index [NumberField F] [Module.Finite ℤ X] [Module.Finite ℤ M] :
    Nat.card (Components ρ) =
      Nat.card (fixedMap (dualCharacterMap ρ σ p hp)).range * Nat.card (Components σ) :=
  index_formula (C := Additive (Components σ)) (D := Additive (Components ρ))
    (fixedInclusion (dualCharacterMap ρ σ p hp)) (fixedMap (dualCharacterMap ρ σ p hp))
    (toComponents σ) (toComponents ρ) (toComponents_surjective σ) (toComponents_surjective ρ)
    (ker_fixedMap _ (dual_injective ρ σ p hp hs))
    (ker_comp_inclusion ρ σ p hp hs ht) (ker_le_inclusion ρ σ p hp hs ht)

end Langlands.Stabilization.Geometric.Descent.Parameter

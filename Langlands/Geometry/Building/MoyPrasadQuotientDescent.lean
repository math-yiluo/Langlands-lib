import Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement

/-! # Descent of Moy–Prasad quotient isomorphisms to fixed points

A type `Γ` of operators acts by arbitrary maps on a group `G` and on an additive group `V`. Elements of
`G'` and `V'` map to fixed points through `ι : G' →* G` and `κ : V' →+ V`. A surjective
homomorphism from `H₁ ≤ G` onto a quotient `Q` of `g₁ ≤ V` with kernel `H₂` that commutes with
`Γ` (in the relational form used by the Galois statements of the Library) induces a surjective
homomorphism from `ι⁻¹(H₁)` onto `κ⁻¹(g₁) / κ⁻¹(g₂)` with kernel `ι⁻¹(H₂)`, provided every
`Γ`-fixed class of `H₁ / H₂` and of `g₁ / g₂` has a representative in the image of `ι`,
respectively `κ`. This is the descent step in KP §13.5 from the maximal unramified extension
to the base field.
-/

noncomputable section

namespace Langlands.Geometry.Building

variable {Γ G G' V V' Q : Type*} [Group G] [Group G'] [AddCommGroup V] [AddCommGroup V']
  [AddCommGroup Q]

/-- Relational equivariance of the quotient comparison presented by `φ` and `q`.
When `g` and `X` represent corresponding classes, the images under each operator
belong to `H₁` and `g₁` and again represent corresponding classes. -/
abbrev MoyPrasadQuotientEquivariant {H₁ : Subgroup G} {g₁ : AddSubgroup V}
    (act : Γ → G → G) (actV : Γ → V → V) (φ : H₁ →* Multiplicative Q) (q : g₁ →+ Q) :
    Prop :=
  ∀ (σ : Γ) (g : H₁) (X : g₁), φ g = Multiplicative.ofAdd (q X) →
    ∃ (hg : act σ g ∈ H₁) (hX : actV σ X ∈ g₁),
      φ ⟨_, hg⟩ = Multiplicative.ofAdd (q ⟨_, hX⟩)

/-- **Descent of a quotient isomorphism to fixed points.** Let `φ : H₁ → Q` be surjective with
kernel `H₂` and let `q : g₁ → Q` be surjective with kernel `g₂`, so that `φ` and `q` together
present an isomorphism `H₁ / H₂ ≅ g₁ / g₂`. Assume that it commutes with the actions `act`
and `actV` of `Γ` (`hequiv`), that `ι` and `κ` take values in fixed points, and that every
fixed class of `H₁ / H₂` (`hP`) and of `g₁ / g₂` (`hL`) contains an element of the image of
`ι`, respectively `κ`. Then `ι⁻¹(H₁) / ι⁻¹(H₂) ≅ κ⁻¹(g₁) / κ⁻¹(g₂)`. -/
theorem hasMoyPrasadQuotientIso_comap_of_fixedRepresentatives
    {H₁ H₂ : Subgroup G} {g₁ g₂ : AddSubgroup V} (hH : H₂ ≤ H₁) (hg : g₂ ≤ g₁)
    (act : Γ → G → G) (actV : Γ → V → V) (ι : G' →* G) (κ : V' →+ V)
    (hι : ∀ σ x, act σ (ι x) = ι x) (hκ : ∀ σ X, actV σ (κ X) = κ X)
    (φ : H₁ →* Multiplicative Q) (hφ : Function.Surjective φ)
    (hker : φ.ker = H₂.subgroupOf H₁)
    (q : g₁ →+ Q) (hq : Function.Surjective q) (hqker : ∀ X : g₁, q X = 0 ↔ (X : V) ∈ g₂)
    (hequiv : MoyPrasadQuotientEquivariant act actV φ q)
    (hP : ∀ g ∈ H₁, (∀ σ, g⁻¹ * act σ g ∈ H₂) → ∃ h ∈ H₂, g * h ∈ ι.range)
    (hL : ∀ X ∈ g₁, (∀ σ, actV σ X - X ∈ g₂) → ∃ Y ∈ g₂, X + Y ∈ κ.range) :
    HasMoyPrasadQuotientIso (H₁.comap ι) (H₂.comap ι) (g₁.comap κ) (g₂.comap κ) := by
  classical
  set g₁' := g₁.comap κ
  set g₂' := g₂.comap κ
  -- The composite `κ⁻¹(g₁) → g₁ → Q` and the induced injective map on the quotient.
  let κ₁ : g₁' →+ Q := q.comp ((κ.comp g₁'.subtype).codRestrict g₁ fun X => X.property)
  have hκ₁ : ∀ X : g₁', κ₁ X = q ⟨κ X, X.property⟩ := fun _ => rfl
  have hκ₁ker : ∀ X : g₁', κ₁ X = 0 ↔ X ∈ g₂'.addSubgroupOf g₁' := by
    intro X
    rw [hκ₁, hqker, AddSubgroup.mem_addSubgroupOf]
    rfl
  let κq : g₁' ⧸ g₂'.addSubgroupOf g₁' →+ Q :=
    QuotientAddGroup.lift _ κ₁ fun X hX => (hκ₁ker X).mpr hX
  have hκq : ∀ X : g₁', κq (QuotientAddGroup.mk X) = κ₁ X := fun _ => rfl
  have hκq_inj : Function.Injective κq := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H X =>
      rw [hκq, hκ₁ker] at hx
      exact (QuotientAddGroup.eq_zero_iff X).mpr hx
  -- The composite `ι⁻¹(H₁) → H₁ → Q`.
  let ψ : H₁.comap ι →* Multiplicative Q :=
    φ.comp ((ι.comp (H₁.comap ι).subtype).codRestrict H₁ fun g => g.property)
  have hψ : ∀ g : H₁.comap ι, ψ g = φ ⟨ι g, g.property⟩ := fun _ => rfl
  -- Fixed classes of `H₁ / H₂` contain points of `G'`.
  have hfixP : ∀ (g : H₁) (X' : V') (hX' : κ X' ∈ g₁),
      φ g = Multiplicative.ofAdd (q ⟨κ X', hX'⟩) → ∀ σ, (g : G)⁻¹ * act σ g ∈ H₂ := by
    intro g X' hX' hgX σ
    obtain ⟨hg, hX, he⟩ := hequiv σ g ⟨κ X', hX'⟩ hgX
    have hXe : (⟨actV σ (κ X'), hX⟩ : g₁) = ⟨κ X', hX'⟩ := Subtype.ext (hκ σ X')
    rw [hXe, ← hgX] at he
    have hmem : g⁻¹ * ⟨act σ g, hg⟩ ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    rw [hker, Subgroup.mem_subgroupOf] at hmem
    exact hmem
  -- Values of `ψ` lie in the image of `κq`.
  have hrange : ∀ g : H₁.comap ι, ∃ x, κq x = Multiplicative.toAdd (ψ g) := by
    intro g
    obtain ⟨X, hX⟩ := hq (Multiplicative.toAdd (φ ⟨ι g, g.property⟩))
    have hgX : φ ⟨ι g, g.property⟩ = Multiplicative.ofAdd (q X) := by
      rw [hX, ofAdd_toAdd]
    have hfix : ∀ σ, actV σ X - X ∈ g₂ := by
      intro σ
      obtain ⟨hg, hX', he⟩ := hequiv σ ⟨ι g, g.property⟩ X hgX
      have hge : (⟨act σ (ι g), hg⟩ : H₁) = ⟨ι g, g.property⟩ := Subtype.ext (hι σ g)
      rw [hge, hgX] at he
      have h0 : q (⟨actV σ X, hX'⟩ - X) = 0 := by
        rw [map_sub, ← Multiplicative.ofAdd.injective he, sub_self]
      exact (hqker _).mp h0
    obtain ⟨Y, hY, X', hX'⟩ := hL X X.property hfix
    have hX'g : κ X' ∈ g₁ := by
      rw [hX']
      exact g₁.add_mem X.property (hg hY)
    refine ⟨QuotientAddGroup.mk ⟨X', hX'g⟩, ?_⟩
    rw [hκq, hκ₁, hψ, ← hX]
    have hsum : (⟨κ X', hX'g⟩ : g₁) = X + ⟨Y, hg hY⟩ := Subtype.ext hX'
    rw [hsum, map_add, (hqker ⟨Y, hg hY⟩).mpr hY, add_zero]
  choose f hf using hrange
  let φ' : H₁.comap ι →* Multiplicative (g₁' ⧸ g₂'.addSubgroupOf g₁') :=
    { toFun := fun g => Multiplicative.ofAdd (f g)
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply hκq_inj
        rw [toAdd_ofAdd, hf, map_one, toAdd_one, toAdd_one, map_zero]
      map_mul' := fun a b => by
        apply Multiplicative.toAdd.injective
        apply hκq_inj
        rw [toAdd_ofAdd, hf, map_mul, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd,
          map_add, hf, hf] }
  have hφ' : ∀ g, κq (Multiplicative.toAdd (φ' g)) = Multiplicative.toAdd (ψ g) := fun g => hf g
  refine ⟨φ', ?_, ?_⟩
  · intro x
    induction x using Multiplicative.rec with
    | ofAdd x =>
    induction x using QuotientAddGroup.induction_on with
    | H X =>
      obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd (q ⟨κ X, X.property⟩))
      obtain ⟨h, hh, g', hg'⟩ := hP g g.property (hfixP g X X.property hg)
      have hg'H : ι g' ∈ H₁ := by
        rw [hg']
        exact H₁.mul_mem g.property (hH hh)
      refine ⟨⟨g', hg'H⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      apply hκq_inj
      rw [hφ', hψ, toAdd_ofAdd, hκq, hκ₁]
      have hsplit : (⟨ι g', hg'H⟩ : H₁) = g * ⟨h, hH hh⟩ := Subtype.ext hg'
      have hhker : (⟨h, hH hh⟩ : H₁) ∈ φ.ker := by
        rw [hker, Subgroup.mem_subgroupOf]
        exact hh
      rw [hsplit, map_mul, MonoidHom.mem_ker.mp hhker, mul_one, hg, toAdd_ofAdd]
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    have h1 : φ' g = 1 ↔ ψ g = 1 := by
      constructor
      · intro h
        have := hφ' g
        rw [h, toAdd_one, map_zero] at this
        exact Multiplicative.toAdd.injective this.symm
      · intro h
        apply Multiplicative.toAdd.injective
        apply hκq_inj
        rw [hφ', h, toAdd_one, toAdd_one, map_zero]
    rw [h1, hψ, ← MonoidHom.mem_ker, hker, Subgroup.mem_subgroupOf]

end Langlands.Geometry.Building

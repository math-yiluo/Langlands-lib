import Langlands.Endoscopy.TransferFactor.DeltaIIITwo
import Langlands.Endoscopy.TransferFactor.Toral

/-! # The change of χ-data: cochains of LS (2.5), cocycles of `Δ_III₂`, terms of `Δ_II`

Langlands–Shelstad, *On the definition of transfer factors*, (2.5), (2.6.3) and Lemmas 3.3.D
and 3.5.A. This module proves the parts of the change of χ-data that do not involve the groups
`G`, `H` or the Langlands correspondence for tori:

* when the Weil-side χ-data `χ` are replaced by `χ' = χ ζ`, the cochain `r_p` of (2.5) is
  multiplied by the product over the chosen representatives `α` of the orbit cochains built from
  `ζ`. Each orbit cochain is a 1-cocycle when `ζ_α` is a character of `W_{+α}` that is inverted
  by conjugation by an element of `W_{±α} \ W_{+α}` and is trivial on the squares of such
  elements, as `ζ = χ'/χ` is;
* so χ-data embeddings and the cocycles of LS §3.5 change by these products (LS (2.6.3));
* the terms of `Δ_II` for `χ'` are those for `χ` times terms of `χ'/χ`, and the values `α(γ)`
  and `(α(γ) - 1)/a_α` lie in `F_α` (LS Lemmas 3.3.D and 3.5.A);
* a function constant on the pairs of orbits `±O` has the same product over the elements in
  `RH` of a set of representatives for `R` as over a set of representatives for `RH`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.TransferFactor

open Multiplicative Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter

universe u v w x

section TensorPoint

variable {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

theorem tensorPoint_apply (z : ℂˣ) (α : X) (y : Multiplicative Y) :
    tensorPoint pair z α y = z ^ pair α (toAdd y) := rfl

theorem tensorPoint_mul (z z' : ℂˣ) (α : X) :
    tensorPoint pair (z * z') α = tensorPoint pair z α * tensorPoint pair z' α := by
  refine MonoidHom.ext fun y => ?_
  simp only [tensorPoint_apply, MonoidHom.mul_apply, mul_zpow]

theorem tensorPoint_inv (z : ℂˣ) (α : X) :
    tensorPoint pair z⁻¹ α = tensorPoint pair z (-α) := by
  refine MonoidHom.ext fun y => ?_
  simp only [tensorPoint_apply, inv_zpow', map_neg, LinearMap.neg_apply]

theorem tensorPoint_one (α : X) : tensorPoint pair 1 α = 1 := by
  refine MonoidHom.ext fun y => ?_
  simp only [tensorPoint_apply, one_zpow, MonoidHom.one_apply]

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  (ρ : Representation ℤ Γ X) (ρY : Representation ℤ Γ Y)

/-- `w ↦ σ_w` acting on `T̂` transports the character `z ⊗ α` to `z ⊗ σ_w α` when the
pairing is Galois invariant. -/
theorem dualAct_tensorPoint (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y) (w : W)
    (z : ℂˣ) (α : X) :
    dualAct q ρY w (tensorPoint pair z α) = tensorPoint pair z (ρ (q w) α) := by
  refine MonoidHom.ext fun y => ?_
  show z ^ pair α (ρY (q w)⁻¹ (toAdd y)) = z ^ pair (ρ (q w) α) (toAdd y)
  rw [← hpair (q w) α (ρY (q w)⁻¹ (toAdd y)), Representation.self_inv_apply]

theorem ChiDataCochain.dualAct_mul (w : W) (t t' : Multiplicative Y →* ℂˣ) :
    dualAct q ρY w (t * t') = dualAct q ρY w t * dualAct q ρY w t' := rfl

theorem dualAct_prod {ι : Type*} (s : Finset ι) (f : ι → Multiplicative Y →* ℂˣ) (w : W) :
    dualAct q ρY w (∏ i ∈ s, f i) = ∏ i ∈ s, dualAct q ρY w (f i) :=
  map_prod (MonoidHom.compHom' (ρY (q w)⁻¹).toAddMonoidHom.toMultiplicative) f s

end TensorPoint

section Transversal

variable {W : Type u} [Group W]

theorem cosetRep_spec {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S)
    {a : W} (ha : a ∈ A) : cosetRep H S a ∈ S ∧ a * (cosetRep H S a)⁻¹ ∈ H := by
  have h : ∃ t, t ∈ S ∧ a * t⁻¹ ∈ H := (hS.2 a ha).exists
  unfold cosetRep
  rw [dite_eq_left h]
  exact h.choose_spec

theorem cosetRep_eq {H : Subgroup W} {A S : Set W} (hS : IsRightTransversalIn H A S)
    {a t : W} (ha : a ∈ A) (ht : t ∈ S) (hat : a * t⁻¹ ∈ H) : cosetRep H S a = t :=
  (hS.2 a ha).unique (cosetRep_spec hS ha) ⟨ht, hat⟩

theorem cosetCocycle_mem {H : Subgroup W} {S : Set W}
    (hS : IsRightTransversalIn H Set.univ S) (t w : W) : cosetCocycle H S t w ∈ H :=
  (cosetRep_spec hS (Set.mem_univ (t * w))).2

/-- `rep(t w w') = rep(rep(t w) w')`. -/
theorem cosetRep_mul {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    (t w w' : W) :
    cosetRep H S (t * (w * w')) = cosetRep H S (cosetRep H S (t * w) * w') := by
  obtain ⟨-, h₁⟩ := cosetRep_spec hS (Set.mem_univ (t * w))
  obtain ⟨h₂S, h₂⟩ := cosetRep_spec hS (Set.mem_univ (cosetRep H S (t * w) * w'))
  refine cosetRep_eq hS (Set.mem_univ _) h₂S ?_
  have := H.mul_mem h₁ h₂
  convert this using 1
  group

/-- LS (2.5): `u_i(w w') = u_i(w) u_{i'}(w')`, where `w_i w = u_i(w) w_{i'}`. -/
theorem cosetCocycle_mul {H : Subgroup W} {S : Set W} (hS : IsRightTransversalIn H Set.univ S)
    (t w w' : W) :
    cosetCocycle H S t (w * w') =
      cosetCocycle H S t w * cosetCocycle H S (cosetRep H S (t * w)) w' := by
  unfold cosetCocycle
  rw [cosetRep_mul hS t w w']
  group

/-- Right multiplication by `w` permutes a right transversal: `∏_{t ∈ S} f(rep(t w)) =
∏_{t ∈ S} f(t)`. -/
theorem prod_cosetRep_mul {M : Type*} [CommMonoid M] {H : Subgroup W} {S : Finset W}
    (hS : IsRightTransversalIn H Set.univ (S : Set W)) (w : W) (f : W → M) :
    ∏ t ∈ S, f (cosetRep H S (t * w)) = ∏ t ∈ S, f t := by
  refine Finset.prod_nbij' (fun t => cosetRep H S (t * w)) (fun t => cosetRep H S (t * w⁻¹))
    (fun t _ => (cosetRep_spec hS (Set.mem_univ (t * w))).1)
    (fun t _ => (cosetRep_spec hS (Set.mem_univ (t * w⁻¹))).1) ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨-, h₁⟩ := cosetRep_spec hS (Set.mem_univ (t * w))
    refine cosetRep_eq hS (Set.mem_univ _) (Finset.mem_coe.mpr ht) ?_
    have := H.inv_mem h₁
    convert this using 1
    group
  · intro t ht
    obtain ⟨-, h₁⟩ := cosetRep_spec hS (Set.mem_univ (t * w⁻¹))
    refine cosetRep_eq hS (Set.mem_univ _) (Finset.mem_coe.mpr ht) ?_
    have := H.inv_mem h₁
    convert this using 1
    group

end Transversal

section Section

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)

theorem plusStabilizer_le_pmStabilizer (α : X) : plusStabilizer q ρ α ≤ pmStabilizer q ρ α :=
  fun _ h => Or.inl h

theorem inv_apply_of_mem_plus {α : X} {w : W} (h : w ∈ plusStabilizer q ρ α) :
    ρ (q w)⁻¹ α = α := by
  have := (plusStabilizer q ρ α).inv_mem h
  change ρ (q w⁻¹) α = α at this
  rwa [map_inv] at this

theorem apply_of_mem_pm_not_mem_plus {α : X} {w : W} (h : w ∈ pmStabilizer q ρ α)
    (h' : w ∉ plusStabilizer q ρ α) : ρ (q w) α = -α :=
  h.resolve_left h'

theorem inv_apply_of_mem_pm_not_mem_plus {α : X} {w : W} (h : w ∈ pmStabilizer q ρ α)
    (h' : w ∉ plusStabilizer q ρ α) : ρ (q w)⁻¹ α = -α := by
  have e := apply_of_mem_pm_not_mem_plus q ρ h h'
  have := Representation.inv_self_apply ρ (q w) α
  rw [e, map_neg] at this
  rw [← neg_neg (ρ (q w)⁻¹ α), this]

theorem conj_mem_plus {α : X} {g v : W} (hg : g ∈ pmStabilizer q ρ α)
    (hv : v ∈ plusStabilizer q ρ α) : g * v * g⁻¹ ∈ plusStabilizer q ρ α := by
  by_cases hp : g ∈ plusStabilizer q ρ α
  · exact (plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).mul_mem hp hv)
      ((plusStabilizer q ρ α).inv_mem hp)
  · change ρ (q (g * v * g⁻¹)) α = α
    have hv' : ρ (q v) α = α := hv
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, Module.End.mul_apply,
      Module.End.mul_apply, inv_apply_of_mem_pm_not_mem_plus q ρ hg hp, map_neg, hv', map_neg,
      apply_of_mem_pm_not_mem_plus q ρ hg hp, neg_neg]

theorem mul_mem_plus_of_not {α : X} {g g' : W} (hg : g ∈ pmStabilizer q ρ α)
    (hgp : g ∉ plusStabilizer q ρ α) (hg' : g' ∈ pmStabilizer q ρ α)
    (hgp' : g' ∉ plusStabilizer q ρ α) : g * g' ∈ plusStabilizer q ρ α := by
  change ρ (q (g * g')) α = α
  rw [map_mul, map_mul, Module.End.mul_apply, apply_of_mem_pm_not_mem_plus q ρ hg' hgp',
    map_neg, apply_of_mem_pm_not_mem_plus q ρ hg hgp, neg_neg]

theorem mul_not_mem_plus_left {α : X} {g v : W} (hg : g ∉ plusStabilizer q ρ α)
    (hv : v ∈ plusStabilizer q ρ α) : g * v ∉ plusStabilizer q ρ α := fun h => hg (by
  simpa using (plusStabilizer q ρ α).mul_mem h ((plusStabilizer q ρ α).inv_mem hv))

theorem mul_not_mem_plus_right {α : X} {g v : W} (hg : g ∉ plusStabilizer q ρ α)
    (hv : v ∈ plusStabilizer q ρ α) : v * g ∉ plusStabilizer q ρ α := fun h => hg (by
  simpa using (plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).inv_mem hv) h)

variable {α : X} {v₀ v₁ : W}

theorem cosetRep_plus_of_mem (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    {u : W} (hu : u ∈ plusStabilizer q ρ α) :
    cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) = v₀ := by
  refine cosetRep_eq hv ?_ (Set.mem_insert _ _) ?_
  · exact plusStabilizer_le_pmStabilizer q ρ α ((plusStabilizer q ρ α).mul_mem hv₀ hu)
  · exact (plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).mul_mem hv₀ hu)
      ((plusStabilizer q ρ α).inv_mem hv₀)

theorem cosetRep_plus_of_not_mem (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    {u : W} (hu : u ∈ pmStabilizer q ρ α) (hu' : u ∉ plusStabilizer q ρ α) :
    cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) = v₁ ∧
      v₀ * u * v₁⁻¹ ∈ plusStabilizer q ρ α ∧ v₁ ∈ pmStabilizer q ρ α ∧
      v₁ ∉ plusStabilizer q ρ α := by
  have hmem : v₀ * u ∈ pmStabilizer q ρ α :=
    (pmStabilizer q ρ α).mul_mem (plusStabilizer_le_pmStabilizer q ρ α hv₀) hu
  obtain ⟨hS, hH⟩ := cosetRep_spec hv hmem
  have hne : cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) ≠ v₀ := by
    intro h
    rw [h] at hH
    apply hu'
    have := (plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).mul_mem
      ((plusStabilizer q ρ α).inv_mem hv₀) hH) hv₀
    convert this using 1
    group
  have h₁ : cosetRep (plusStabilizer q ρ α) {v₀, v₁} (v₀ * u) = v₁ := by
    rcases hS with h | h
    · exact absurd h hne
    · exact h
  rw [h₁] at hH
  refine ⟨h₁, hH, hv.1 (Set.mem_insert_of_mem _ rfl), fun hv₁ => hu' ?_⟩
  have := (plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).mul_mem
    ((plusStabilizer q ρ α).inv_mem hv₀) hH) hv₁
  convert this using 1
  group

/-- The conditions on `ζ_α` under which the section `s` of LS (2.5) built from `ζ` is a
crossed homomorphism of `W_{±α}`: `ζ_α` is a character of `W_{+α}`, conjugation by an element
of `W_{±α} \ W_{+α}` inverts it, and it is trivial on `g²` when `σ_g α = -α`. These hold for
`ζ = χ'/χ` when `χ` and `χ'` are Weil-side χ-data (`IsWeilChiDatum`). -/
structure IsChiQuotientAt (ζ : X → W → ℂˣ) (α : X) : Prop where
  map_mul : ∀ v ∈ plusStabilizer q ρ α, ∀ v' ∈ plusStabilizer q ρ α,
    ζ α (v * v') = ζ α v * ζ α v'
  conj : ∀ g ∈ pmStabilizer q ρ α, g ∉ plusStabilizer q ρ α →
    ∀ v ∈ plusStabilizer q ρ α, ζ α (g * v * g⁻¹) = (ζ α v)⁻¹
  sq : ∀ g, ρ (q g) α = -α → ζ α (g * g) = 1

variable {q ρ} {ζ : X → W → ℂˣ}

theorem IsChiQuotientAt.map_one (h : IsChiQuotientAt q ρ ζ α) : ζ α 1 = 1 := by
  have := h.map_mul 1 (plusStabilizer q ρ α).one_mem 1 (plusStabilizer q ρ α).one_mem
  rw [mul_one] at this
  exact mul_eq_left.mp this.symm

theorem IsChiQuotientAt.conj_plus (h : IsChiQuotientAt q ρ ζ α) {g : W}
    (hg : g ∈ plusStabilizer q ρ α) {v : W} (hv : v ∈ plusStabilizer q ρ α) :
    ζ α (g * v * g⁻¹) = ζ α v := by
  rw [h.map_mul _ ((plusStabilizer q ρ α).mul_mem hg hv) _ ((plusStabilizer q ρ α).inv_mem hg),
    h.map_mul _ hg _ hv]
  have h1 := h.map_mul g hg g⁻¹ ((plusStabilizer q ρ α).inv_mem hg)
  rw [mul_inv_cancel, h.map_one] at h1
  rw [mul_right_comm, ← h1, one_mul]

/-- The value of the section `s(u) = ζ_α(v₀(u))` of LS (2.5) on `W_{+α}`. -/
theorem chiSection_of_mem (h : IsChiQuotientAt q ρ ζ α) (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    {u : W} (hu : u ∈ plusStabilizer q ρ α) :
    chiSection q ρ ζ α v₀ v₁ u = ζ α u := by
  unfold chiSection cosetCocycle
  rw [cosetRep_plus_of_mem q ρ hv₀ hv hu]
  exact h.conj_plus hv₀ hu

open Classical in
/-- The section `s` of LS (2.5) built from `ζ` is a crossed homomorphism of `W_{±α}` for the
sign action through `W_{±α}/W_{+α}`. -/
theorem chiSection_mul (h : IsChiQuotientAt q ρ ζ α) (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁})
    {u u' : W} (hu : u ∈ pmStabilizer q ρ α) (hu' : u' ∈ pmStabilizer q ρ α) :
    chiSection q ρ ζ α v₀ v₁ (u * u') = chiSection q ρ ζ α v₀ v₁ u *
      (if u ∈ plusStabilizer q ρ α then chiSection q ρ ζ α v₀ v₁ u'
        else (chiSection q ρ ζ α v₀ v₁ u')⁻¹) := by
  have hP₀ := plusStabilizer_le_pmStabilizer q ρ α
  by_cases hp : u ∈ plusStabilizer q ρ α
  · rw [ite_eq_left hp, chiSection_of_mem h hv₀ hv hp]
    by_cases hp' : u' ∈ plusStabilizer q ρ α
    · rw [chiSection_of_mem h hv₀ hv hp', chiSection_of_mem h hv₀ hv
        ((plusStabilizer q ρ α).mul_mem hp hp'), h.map_mul _ hp _ hp']
    · obtain ⟨e₁, m₁, -, -⟩ := cosetRep_plus_of_not_mem q ρ hv₀ hv hu' hp'
      obtain ⟨e₂, -, -, -⟩ := cosetRep_plus_of_not_mem q ρ hv₀ hv
        ((pmStabilizer q ρ α).mul_mem hu hu') (mul_not_mem_plus_right q ρ hp' hp)
      unfold chiSection cosetCocycle
      rw [e₁, e₂]
      have hc : v₀ * (u * u') * v₁⁻¹ = (v₀ * u * v₀⁻¹) * (v₀ * u' * v₁⁻¹) := by group
      rw [hc, h.map_mul _ ((plusStabilizer q ρ α).mul_mem ((plusStabilizer q ρ α).mul_mem hv₀ hp)
        ((plusStabilizer q ρ α).inv_mem hv₀)) _ m₁, h.conj_plus hv₀ hp]
  · rw [ite_eq_right hp]
    obtain ⟨e₁, m₁, hv₁m, hv₁p⟩ := cosetRep_plus_of_not_mem q ρ hv₀ hv hu hp
    by_cases hp' : u' ∈ plusStabilizer q ρ α
    · obtain ⟨e₂, -, -, -⟩ := cosetRep_plus_of_not_mem q ρ hv₀ hv
        ((pmStabilizer q ρ α).mul_mem hu hu') (mul_not_mem_plus_left q ρ hp hp')
      rw [chiSection_of_mem h hv₀ hv hp']
      unfold chiSection cosetCocycle
      rw [e₁, e₂]
      have hc : v₀ * (u * u') * v₁⁻¹ = (v₀ * u * v₁⁻¹) * (v₁ * u' * v₁⁻¹) := by group
      rw [hc, h.map_mul _ m₁ _ (conj_mem_plus q ρ hv₁m hp'), h.conj v₁ hv₁m hv₁p u' hp']
    · obtain ⟨e₂, m₂, -, -⟩ := cosetRep_plus_of_not_mem q ρ hv₀ hv hu' hp'
      have huu : u * u' ∈ plusStabilizer q ρ α := mul_mem_plus_of_not q ρ hu hp hu' hp'
      unfold chiSection cosetCocycle
      rw [e₁, e₂, cosetRep_plus_of_mem q ρ hv₀ hv huu]
      have hg : v₁ * v₀⁻¹ ∈ pmStabilizer q ρ α :=
        (pmStabilizer q ρ α).mul_mem hv₁m (hP₀ ((plusStabilizer q ρ α).inv_mem hv₀))
      have hgp : v₁ * v₀⁻¹ ∉ plusStabilizer q ρ α :=
        mul_not_mem_plus_left q ρ hv₁p ((plusStabilizer q ρ α).inv_mem hv₀)
      have hc : v₀ * (u * u') * v₀⁻¹ = (v₀ * u * v₁⁻¹) *
          ((v₁ * v₀⁻¹) * (v₀ * u' * v₁⁻¹) * (v₁ * v₀⁻¹)⁻¹) * ((v₁ * v₀⁻¹) * (v₁ * v₀⁻¹)) := by
        group
      rw [hc, h.map_mul _ ((plusStabilizer q ρ α).mul_mem m₁ (conj_mem_plus q ρ hg m₂)) _
        (mul_mem_plus_of_not q ρ hg hgp hg hgp), h.map_mul _ m₁ _ (conj_mem_plus q ρ hg m₂),
        h.conj _ hg hgp _ m₂, h.sq _ (apply_of_mem_pm_not_mem_plus q ρ hg hgp), mul_one]

end Section

section Cocycle

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y) (pair : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ)

/-- LS (2.5), (2.6.3): the orbit cochain `w ↦ ∏ᵢ ζ_α(v₀(uᵢ(w))) ⊗ σᵢ⁻¹α` built from `ζ` is a
1-cocycle of `W` in `T̂` when `ζ_α` satisfies `IsChiQuotientAt` and the pairing is Galois
invariant. -/
theorem orbitCochain_isDualCocycle (hpair : ∀ σ x y, pair (ρ σ x) (ρY σ y) = pair x y)
    {ζ : X → W → ℂˣ} {α : X} {S : Finset W} {v₀ v₁ : W} (h : IsChiQuotientAt q ρ ζ α)
    (hS : IsRightTransversalIn (pmStabilizer q ρ α) Set.univ (S : Set W))
    (hv₀ : v₀ ∈ plusStabilizer q ρ α)
    (hv : IsRightTransversalIn (plusStabilizer q ρ α) (pmStabilizer q ρ α) {v₀, v₁}) :
    IsDualCocycle q ρY (orbitCochain q ρ pair ζ α S v₀ v₁) := by
  intro w w'
  unfold orbitCochain
  rw [dualAct_prod]
  have key : ∀ t ∈ S,
      tensorPoint pair (chiSection q ρ ζ α v₀ v₁
        (cosetCocycle (pmStabilizer q ρ α) S t (w * w'))) (ρ (q t)⁻¹ α) =
      tensorPoint pair (chiSection q ρ ζ α v₀ v₁
        (cosetCocycle (pmStabilizer q ρ α) S t w)) (ρ (q t)⁻¹ α) *
      (fun t' => dualAct q ρY w (tensorPoint pair (chiSection q ρ ζ α v₀ v₁
        (cosetCocycle (pmStabilizer q ρ α) S t' w')) (ρ (q t')⁻¹ α)))
        (cosetRep (pmStabilizer q ρ α) S (t * w)) := by
    intro t _
    set u := cosetCocycle (pmStabilizer q ρ α) (S : Set W) t w with hu_def
    set t' := cosetRep (pmStabilizer q ρ α) (S : Set W) (t * w) with ht'_def
    have hu : u ∈ pmStabilizer q ρ α := cosetCocycle_mem hS t w
    have hu' : cosetCocycle (pmStabilizer q ρ α) S t' w' ∈ pmStabilizer q ρ α :=
      cosetCocycle_mem hS t' w'
    have hqt : (q t)⁻¹ = q w * (q t')⁻¹ * (q u)⁻¹ := by
      have hu_eq : u = t * w * t'⁻¹ := rfl
      rw [hu_eq]
      simp only [map_mul, map_inv]
      group
    have hsplit : ρ (q t)⁻¹ α = ρ (q w) (ρ (q t')⁻¹ (ρ (q u)⁻¹ α)) := by
      rw [hqt, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    simp only
    rw [cosetCocycle_mul hS t w w', chiSection_mul h hv₀ hv hu hu', tensorPoint_mul,
      dualAct_tensorPoint pair q ρ ρY hpair]
    congr 1
    by_cases hp : u ∈ plusStabilizer q ρ α
    · rw [ite_eq_left hp, hsplit, inv_apply_of_mem_plus q ρ hp]
    · rw [ite_eq_right hp, tensorPoint_inv, hsplit, inv_apply_of_mem_pm_not_mem_plus q ρ hu hp,
        map_neg, map_neg, neg_neg]
  rw [Finset.prod_congr rfl key, Finset.prod_mul_distrib]
  congr 1
  exact prod_cosetRep_mul (f := fun t' => dualAct q ρY w (tensorPoint pair (chiSection q ρ ζ α v₀
    v₁ (cosetCocycle (pmStabilizer q ρ α) S t' w')) (ρ (q t')⁻¹ α))) hS w

/-- The orbit cochain is multiplicative in the χ-data. -/
theorem orbitCochain_mul (χ ζ : X → W → ℂˣ) (α : X) (S : Finset W) (v₀ v₁ w : W) :
    orbitCochain q ρ pair (fun β w => χ β w * ζ β w) α S v₀ v₁ w =
      orbitCochain q ρ pair χ α S v₀ v₁ w * orbitCochain q ρ pair ζ α S v₀ v₁ w := by
  unfold orbitCochain
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact tensorPoint_mul pair _ _ _

/-- LS (2.6.3): replacing `χ` by `χ ζ` multiplies the cochain `r_p` of (2.5) by the product of
the orbit cochains built from `ζ`, for the same choices `Λ, S, v₀, v₁`. -/
theorem chiCochain_mul (R : Finset X) (χ ζ : X → W → ℂˣ) (p : X → Prop) (Λ : Finset X)
    (S : X → Finset W) (v₀ v₁ : X → W) (w : W) :
    chiCochain q ρ pair R (fun β w => χ β w * ζ β w) p Λ S v₀ v₁ w =
      chiCochain q ρ pair R χ p Λ S v₀ v₁ w *
        ∏ α ∈ Λ, orbitCochain q ρ pair ζ α (S α) (v₀ α) (v₁ α) w := by
  unfold chiCochain
  simp only [orbitCochain_mul, Finset.prod_mul_distrib]
  exact (mul_assoc (G := Multiplicative Y →* ℂˣ) _ _ _).symm

end Cocycle

section CocycleGroup

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {Y : Type x} [AddCommGroup Y] (ρY : Representation ℤ Γ Y)

theorem dualAct_one (w : W) : dualAct q ρY w 1 = 1 := rfl

theorem ChiDataCochain.dualAct_inv (w : W) (t : Multiplicative Y →* ℂˣ) :
    dualAct q ρY w t⁻¹ = (dualAct q ρY w t)⁻¹ := rfl

theorem isDualCocycle_one : IsDualCocycle q ρY 1 := fun _ _ => (mul_one (1 : Multiplicative Y →* ℂˣ)).symm

variable {q ρY}

theorem IsDualCocycle.mul {c c' : W → Multiplicative Y →* ℂˣ} (hc : IsDualCocycle q ρY c)
    (hc' : IsDualCocycle q ρY c') : IsDualCocycle q ρY (c * c') := fun w w' => by
  simp only [Pi.mul_apply, hc w w', hc' w w', ChiDataCochain.dualAct_mul]
  exact mul_mul_mul_comm (c w) (dualAct q ρY w (c w')) (c' w) (dualAct q ρY w (c' w'))

theorem IsDualCocycle.inv {c : W → Multiplicative Y →* ℂˣ} (hc : IsDualCocycle q ρY c) :
    IsDualCocycle q ρY c⁻¹ := fun w w' => by
  simp only [Pi.inv_apply, hc w w', ChiDataCochain.dualAct_inv]
  exact mul_inv (c w) (dualAct q ρY w (c w'))

theorem isDualCocycle_prod {ι : Type*} (s : Finset ι) {c : ι → W → Multiplicative Y →* ℂˣ}
    (h : ∀ i ∈ s, IsDualCocycle q ρY (c i)) : IsDualCocycle q ρY (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDualCocycle_one q ρY
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

variable {T : Type*} [CommGroup T] {pair : (W → Multiplicative Y →* ℂˣ) → T →* ℂˣ}

theorem IsTorusPairing.map_one (hp : IsTorusPairing q ρY pair) : pair 1 = 1 := by
  have e : (1 : W → Multiplicative Y →* ℂˣ) =
      fun w => dualAct q ρY w 1 * (1 : Multiplicative Y →* ℂˣ)⁻¹ :=
    funext fun _ => (mul_inv_cancel (1 : Multiplicative Y →* ℂˣ)).symm
  rw [e]
  exact hp.coboundary 1

theorem IsTorusPairing.map_inv (hp : IsTorusPairing q ρY pair)
    {c : W → Multiplicative Y →* ℂˣ} (hc : IsDualCocycle q ρY c) : pair c⁻¹ = (pair c)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (a := pair c⁻¹) (b := pair c) ?_
  exact (hp.map_mul _ _ hc.inv hc).symm.trans ((congrArg pair (inv_mul_cancel c)).trans hp.map_one)

theorem IsTorusPairing.map_prod (hp : IsTorusPairing q ρY pair) {ι : Type*} (s : Finset ι)
    {c : ι → W → Multiplicative Y →* ℂˣ} (h : ∀ i ∈ s, IsDualCocycle q ρY (c i)) :
    pair (∏ i ∈ s, c i) = ∏ i ∈ s, pair (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.map_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      hp.map_mul _ _ (h i (Finset.mem_insert_self i s))
        (isDualCocycle_prod s fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

end CocycleGroup

section Embedding

variable {W : Type u} [Group W] {n : ℕ} (grp : Subgroup (ComplexGL n × W))
  {ι : Type*} [Fintype ι] {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {Γ : Type v} [Group Γ]
  {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ}

/-- LS (2.6.3): if `c` is the matrix part of a χ-data embedding `ξ_T` for `χ`, then for other
Weil-side χ-data `χ'` the function `w ↦ j(z(w)) c(w)`, with `z` the product of the orbit
cochains of `ζ = χ'/χ` for the choices of `c`, is the matrix part of one for `χ'`. -/
theorem IsChiEmbedding.chiChange {χ χ' : X → W → ℂˣ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
    {s₀ : W → ComplexGL n} {c : W → ComplexGL n}
    (hc : IsChiEmbedding grp P b ρX ρY q χ j x s₀ c)
    (hχ' : IsWeilChiDatum q ρX (pairingRootFinset P) χ') :
    ∃ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W),
      IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ ∧
      IsChiEmbedding grp P b ρX ρY q χ' j x s₀ (fun w =>
        j ((∏ α ∈ Λ, orbitCochain q ρX P.toLinearMap (fun β w => χ' β w / χ β w) α (S α)
          (v₀ α) (v₁ α)) w) * c w) := by
  obtain ⟨_, Λ, S, v₀, v₁, hΛ, hc⟩ := hc
  refine ⟨Λ, S, v₀, v₁, hΛ, hχ', Λ, S, v₀, v₁, hΛ, fun w => ?_⟩
  obtain ⟨ω, m, hωm, hcw⟩ := hc w
  refine ⟨ω, m, hωm, ?_⟩
  have h := chiCochain_mul q ρX P.toLinearMap (pairingRootFinset P) χ
    (fun β w => χ' β w / χ β w) (basePositive P b) Λ S v₀ v₁ w
  simp only [mul_div_cancel] at h
  show j _ * c w = _
  rw [h, hcw, Finset.prod_apply, map_mul]
  generalize chiCochain q ρX P.toLinearMap (pairingRootFinset P) χ (basePositive P b) Λ S v₀ v₁
    w = C
  generalize (∏ α ∈ Λ, orbitCochain q ρX P.toLinearMap (fun β w => χ' β w / χ β w) α (S α)
    (v₀ α) (v₁ α) w) = Z
  have hcomm : j C * j Z = j Z * j C := by
    rw [← map_mul, ← map_mul]
    exact congrArg j (mul_comm C Z)
  rw [hcomm]
  simp only [mul_assoc]

end Embedding

section DeltaIIITwoChange

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} (D : EndoscopicDatum L aL)
  {ι : Type*} {ιH : Type*} [Fintype ι] [Fintype ιH]
  {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} {b : P.Base} {PH : RootPairing ιH ℤ X Y} {bH : PH.Base}
  {Γ : Type v} [Group Γ] {ρX : Representation ℤ Γ X} {ρY : Representation ℤ Γ Y} {q : W →* Γ}

/-- LS (2.6.3) for both groups: if `a` is a cocycle of LS §3.5 for the χ-data `χ`, then for
other χ-data `χ'` the cocycle `z_H · a · z_G⁻¹` is one for `χ'`, where `z_G` and `z_H` are the
products of the orbit cochains of `ζ = χ'/χ` for the choices of the two χ-data embeddings. -/
theorem IsDeltaIIITwoCocycle.chiChange {χ χ' : X → W → ℂˣ}
    {j : (Multiplicative Y →* ℂˣ) →* ComplexGL L.n} {x : ι → Multiplicative ℂ →* ComplexGL L.n}
    {xH : ιH → Multiplicative ℂ →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
    {a : W → Multiplicative Y →* ℂˣ}
    (ha : IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ j x xH s₀ sH a)
    (hχ' : IsWeilChiDatum q ρX (pairingRootFinset P) χ')
    (hχH' : IsWeilChiDatum q ρX (pairingRootFinset PH) χ') :
    ∃ (Λ : Finset X) (S : X → Finset W) (v₀ v₁ : X → W)
      (ΛH : Finset X) (SH : X → Finset W) (v₀H v₁H : X → W),
      IsChiChoice q ρX (pairingRootFinset P) Λ S v₀ v₁ ∧
      IsChiChoice q ρX (pairingRootFinset PH) ΛH SH v₀H v₁H ∧
      IsDeltaIIITwoCocycle D P b PH bH ρX ρY q χ' j x xH s₀ sH
        ((∏ α ∈ ΛH, orbitCochain q ρX PH.toLinearMap (fun β w => χ' β w / χ β w) α (SH α)
            (v₀H α) (v₁H α)) * a *
          (∏ α ∈ Λ, orbitCochain q ρX P.toLinearMap (fun β w => χ' β w / χ β w) α (S α)
            (v₀ α) (v₁ α))⁻¹) := by
  obtain ⟨hsG, hsH, cG, cH, hG, hH, hcH⟩ := ha
  obtain ⟨Λ, S, v₀, v₁, hΛ, hG'⟩ := hG.chiChange L.group hχ'
  obtain ⟨ΛH, SH, v₀H, v₁H, hΛH, hH'⟩ := hH.chiChange D.group hχH'
  refine ⟨Λ, S, v₀, v₁, ΛH, SH, v₀H, v₁H, hΛ, hΛH, hsG, hsH, _, _, hG', hH', fun w => ?_⟩
  rw [hcH w]
  simp only [Pi.mul_apply, Pi.inv_apply, map_mul, mul_assoc]
  congr 2
  have e : ∀ t : Multiplicative Y →* ℂˣ, cG w = j t⁻¹ * (j t * cG w) := fun t =>
    (inv_mul_cancel_left (j t) (cG w)).symm.trans
      (congrArg (· * (j t * cG w)) (map_inv j t).symm)
  exact e _

end DeltaIIITwoChange

section WeilQuotient

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] {q : W →* Γ}
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ Γ X}

/-- For Weil-side χ-data `χ` and `χ'`, the quotient `ζ = χ'/χ` satisfies the conditions of
`IsChiQuotientAt` at every `α ∈ R`: by LS §2.5 (i)–(iii), `ζ_α` is a character of `W_{+α}`,
inverted by conjugation by `W_{±α} \ W_{+α}`, and trivial on `v²` when `σ_v α = -α`. -/
theorem isChiQuotientAt_div {R : Finset X} {χ χ' : X → W → ℂˣ} (hχ : IsWeilChiDatum q ρ R χ)
    (hχ' : IsWeilChiDatum q ρ R χ') {α : X} (hα : α ∈ R) :
    IsChiQuotientAt q ρ (fun β w => χ' β w / χ β w) α where
  map_mul v hv v' hv' := by
    simp only [hχ.map_mul α hα v hv v' hv', hχ'.map_mul α hα v hv v' hv', mul_div_mul_comm]
  conj g hg hgp v hv := by
    have key : ∀ ψ : X → W → ℂˣ, IsWeilChiDatum q ρ R ψ → ψ α (g * v * g⁻¹) = (ψ α v)⁻¹ := by
      intro ψ hψ
      have e := hψ.galois α hα g v hv
      rw [apply_of_mem_pm_not_mem_plus q ρ hg hgp, hψ.neg α hα _ (conj_mem_plus q ρ hg hv)] at e
      rw [← e, inv_inv]
    simp only [key χ hχ, key χ' hχ', inv_div_inv, inv_div]
  sq g hg := by
    simp only [hχ.symmetric α hα g hg, hχ'.symmetric α hα g hg, div_self']

end WeilQuotient

section DeltaII

variable {F : Type u} {K : Type v} [Field F] [Field K] [Algebra F K]
  {X : Type w} [AddCommGroup X] {ρ : Representation ℤ (K ≃ₐ[F] K) X}

/-- `χ'(x) = χ(x) (χ'/χ)(x)` for the values extended by `0` at `0`. -/
theorem chiValue_eq_mul_div (f f' : Kˣ → ℂˣ) (x : K) :
    chiValue f' x = chiValue f x * chiValue (fun y => f' y / f y) x := by
  by_cases h : x = 0
  · simp [chiValue, h]
  · simp only [chiValue, h, ↓reduceDIte]
    rw [← Units.val_mul, mul_div_cancel]

open Classical in
/-- LS Lemma 3.3.D, first step: replacing the χ-data `χ` by `χ'` multiplies `Δ_II` by the
product over the Galois orbits of roots outside `H` of `(χ'/χ)_α((α(γ) - 1)/a_α)`. -/
theorem deltaII_eq_mul_div (R RH : Finset X) (a : X → Kˣ) (χ χ' : X → Kˣ → ℂˣ)
    (γ : Multiplicative X →* Kˣ) :
    deltaII ρ R RH a χ' γ = deltaII ρ R RH a χ γ * ∏ O ∈ orbits ρ (R \ RH),
      chiValue (fun y => χ' O.out y / χ O.out y) (rootArgument a γ O.out) := by
  unfold deltaII
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun O _ => chiValue_eq_mul_div _ _ _

theorem rootValue_ne_zero (γ : Multiplicative X →* Kˣ) (α : X) : rootValue γ α ≠ 0 :=
  (γ (ofAdd α)).ne_zero

theorem rootValue_neg (γ : Multiplicative X →* Kˣ) (α : X) :
    rootValue γ (-α) = (rootValue γ α)⁻¹ := by
  simp only [rootValue, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

/-- `(α(γ)⁻¹ - 1)/a_{-α} = ((α(γ) - 1)/a_α)/α(γ)`. -/
theorem rootArgument_neg {R : Finset X} {a : X → Kˣ} (ha : IsADatum ρ R a)
    (γ : Multiplicative X →* Kˣ) {α : X} (hα : α ∈ R) :
    rootArgument a γ (-α) = rootArgument a γ α / rootValue γ α := by
  have hv := rootValue_ne_zero γ α
  have ha' : (a α : K) ≠ 0 := (a α).ne_zero
  unfold rootArgument
  rw [rootValue_neg, ha.neg α hα]
  field_simp
  ring

/-- For `τ` with `τα = -α`: `α(γ) = x/τ(x)` with `x = (α(γ) - 1)/a_α` (LS, proof of
Lemma 3.5.A), when `x ≠ 0`. -/
theorem rootValue_eq_div_galois {R : Finset X} {a : X → Kˣ} {γ : Multiplicative X →* Kˣ}
    (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ γ) {α : X} (hα : α ∈ R) {τ : K ≃ₐ[F] K}
    (hτ : ρ τ α = -α) (hx : rootArgument a γ α ≠ 0) :
    rootValue γ α = rootArgument a γ α / τ (rootArgument a γ α) := by
  have hv := rootValue_ne_zero γ α
  rw [← rootArgument_galois ha hγ τ hα, hτ, rootArgument_neg ha γ hα]
  field_simp

/-- `(α(γ) - 1)/a_α ∈ F_α`. -/
theorem rootArgument_mem {R : Finset X} {a : X → Kˣ} {γ : Multiplicative X →* Kˣ}
    (ha : IsADatum ρ R a) (hγ : IsRationalPoint ρ γ) {α : X} (hα : α ∈ R)
    (hx : rootArgument a γ α ≠ 0) : Units.mk0 (rootArgument a γ α) hx ∈ rootFieldUnits ρ α := by
  intro τ hτ
  have := rootArgument_galois ha hγ τ hα
  rw [hτ] at this
  exact this.symm

/-- `α(γ) ∈ F_α`. -/
theorem IsRationalPoint.rootValue_mem {γ : Multiplicative X →* Kˣ} (hγ : IsRationalPoint ρ γ) (α : X) :
    γ (ofAdd α) ∈ rootFieldUnits ρ α := by
  intro τ hτ
  rw [← hγ τ α, hτ]

/-- For χ-data `χ, χ'`, the quotient `(χ'/χ)_α` is a character of `F_α^×`. -/
theorem chiDatum_div_map_mul {R : Finset X} {χ χ' : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') {α : X} (hα : α ∈ R) {x y : Kˣ} (hx : x ∈ rootFieldUnits ρ α)
    (hy : y ∈ rootFieldUnits ρ α) :
    χ' α (x * y) / χ α (x * y) = χ' α x / χ α x * (χ' α y / χ α y) := by
  rw [hχ.map_mul α hα x hx y hy, hχ'.map_mul α hα x hx y hy, mul_div_mul_comm]

/-- For χ-data `χ, χ'` and a symmetric root `α`, the quotient `(χ'/χ)_α` is trivial on
`F_{±α}^×`: both restrict to the quadratic character of `F_α/F_{±α}` there. -/
theorem chiDatum_div_eq_one {R : Finset X} {χ χ' : X → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') {α : X} (hα : α ∈ R) (hs : IsSymmetric ρ α) {x : Kˣ}
    (hx : x ∈ pmRootFieldUnits ρ α) : χ' α x / χ α x = 1 := by
  rw [hχ.quadratic α hα hs x hx, hχ'.quadratic α hα hs x hx, div_self']

/-- LS Lemma 3.3.D for a pair of orbits `O, -O`: the factors of `(χ'/χ)` at `α` and `-α`
multiply to `(χ'/χ)_α(α(γ))`, since `(α(γ)⁻¹ - 1)/a_{-α} = ((α(γ) - 1)/a_α)/α(γ)`. -/
theorem chiValue_div_mul_neg {R : Finset X} {a : X → Kˣ} {χ χ' : X → Kˣ → ℂˣ}
    {γ : Multiplicative X →* Kˣ} (ha : IsADatum ρ R a) (hχ : IsChiDatum ρ R χ)
    (hχ' : IsChiDatum ρ R χ') (hγ : IsRationalPoint ρ γ) {α : X} (hα : α ∈ R)
    (hx : rootArgument a γ α ≠ 0) :
    chiValue (fun y => χ' α y / χ α y) (rootArgument a γ α) *
        chiValue (fun y => χ' (-α) y / χ (-α) y) (rootArgument a γ (-α)) =
      ((χ' α (γ (ofAdd α)) / χ α (γ (ofAdd α)) : ℂˣ) : ℂ) := by
  set u := Units.mk0 (rootArgument a γ α) hx with hu_def
  set v := γ (ofAdd α) with hv_def
  have hu : u ∈ rootFieldUnits ρ α := rootArgument_mem ha hγ hα hx
  have hv : v ∈ rootFieldUnits ρ α := IsRationalPoint.rootValue_mem hγ α
  have huv : u / v ∈ rootFieldUnits ρ α := (rootFieldUnits ρ α).div_mem hu hv
  have hx' : rootArgument a γ (-α) ≠ 0 := by
    rw [rootArgument_neg ha γ hα]
    exact div_ne_zero hx (rootValue_ne_zero γ α)
  have hunit : Units.mk0 (rootArgument a γ (-α)) hx' = u / v := by
    ext
    simp only [Units.val_mk0, Units.val_div_eq_div_val, hu_def, hv_def,
      rootArgument_neg ha γ hα, rootValue]
  have hmul := chiDatum_div_map_mul hχ hχ' hα huv hv
  rw [div_mul_cancel] at hmul
  simp only [chiValue, hx, hx', ↓reduceDIte, hunit]
  rw [← Units.val_mul, hχ.neg α hα _ huv, hχ'.neg α hα _ huv]
  congr 1
  change χ' α u / χ α u * ((χ' α (u / v))⁻¹ / (χ α (u / v))⁻¹) = χ' α v / χ α v
  rw [hmul, inv_div_inv]
  generalize χ' α (u / v) = A
  generalize χ α (u / v) = B
  generalize χ' α v = C
  generalize χ α v = D
  rw [mul_comm (A / B), mul_assoc, div_mul_div_cancel, div_self', mul_one]

end DeltaII

section PMConj

variable {W : Type u} [Group W] {Γ : Type v} [Group Γ] (q : W →* Γ)
  {X : Type w} [AddCommGroup X] (ρ : Representation ℤ Γ X)

/-- `β = ±σ_w α` for some `w ∈ W`: `β` lies in the pair of `W`-orbits `±O` of `α` (LS §2.5).
This is the relation in the field `orbit` of `IsChiChoice`. -/
def IsPMConj (β α : X) : Prop := ∃ w : W, β = ρ (q w) α ∨ β = -ρ (q w) α

variable {q ρ}

theorem IsPMConj.refl (α : X) : IsPMConj q ρ α α := ⟨1, Or.inl (by simp)⟩

theorem IsPMConj.symm {α β : X} (h : IsPMConj q ρ β α) : IsPMConj q ρ α β := by
  obtain ⟨w, h | h⟩ := h <;> subst h <;> refine ⟨w⁻¹, ?_⟩
  · exact Or.inl (by rw [map_inv, Representation.inv_self_apply])
  · exact Or.inr (by rw [map_neg, map_inv, Representation.inv_self_apply, neg_neg])

theorem IsPMConj.trans {α β γ : X} (h₁ : IsPMConj q ρ γ β) (h₂ : IsPMConj q ρ β α) :
    IsPMConj q ρ γ α := by
  obtain ⟨w₁, h₁ | h₁⟩ := h₁ <;> obtain ⟨w₂, h₂ | h₂⟩ := h₂ <;> subst h₁ h₂ <;>
    refine ⟨w₁ * w₂, ?_⟩
  · exact Or.inl (by rw [map_mul, map_mul, Module.End.mul_apply])
  · exact Or.inr (by rw [map_neg, map_mul, map_mul, Module.End.mul_apply])
  · exact Or.inr (by rw [map_mul, map_mul, Module.End.mul_apply])
  · exact Or.inl (by rw [map_neg, neg_neg, map_mul, map_mul, Module.End.mul_apply])

theorem IsPMConj.mem {R : Finset X} (hgal : ∀ w, ∀ α ∈ R, ρ (q w) α ∈ R)
    (hneg : ∀ α ∈ R, -α ∈ R) {α β : X} (h : IsPMConj q ρ β α) (hα : α ∈ R) : β ∈ R := by
  obtain ⟨w, rfl | rfl⟩ := h
  · exact hgal w α hα
  · exact hneg _ (hgal w α hα)

variable {R Λ : Finset X} {S : X → Finset W} {v₀ v₁ : X → W}

theorem IsChiChoice.exists_rep (hΛ : IsChiChoice q ρ R Λ S v₀ v₁) {β : X} (hβ : β ∈ R) :
    ∃ α ∈ Λ, IsPMConj q ρ β α := by
  obtain ⟨α, ⟨hα, h⟩, -⟩ := hΛ.orbit β hβ
  exact ⟨α, hα, h⟩

theorem IsChiChoice.eq_of_isPMConj (hΛ : IsChiChoice q ρ R Λ S v₀ v₁) {β α α' : X}
    (hβ : β ∈ R) (hα : α ∈ Λ) (hα' : α' ∈ Λ) (h : IsPMConj q ρ β α)
    (h' : IsPMConj q ρ β α') : α = α' :=
  (hΛ.orbit β hβ).unique ⟨hα, h⟩ ⟨hα', h'⟩

/-- Let `Λ` be choices of LS §2.5 for `R` and `ΛH` choices for a subset `RH ⊆ R` stable under `W`
and negation (the roots of `T` from `H`). A function `V` that is constant on the pairs of orbits
`±O` has the same product over the elements of `Λ` in `RH` as over `ΛH`: both sets contain one
element of each pair of orbits `±O` in `RH`. -/
theorem IsChiChoice.prod_filter_mem_eq [DecidableEq X] {M : Type*} [CommMonoid M]
    {RH ΛH : Finset X}
    {SH : X → Finset W} {v₀H v₁H : X → W}
    (hΛ : IsChiChoice q ρ R Λ S v₀ v₁) (hΛH : IsChiChoice q ρ RH ΛH SH v₀H v₁H)
    (hRH : RH ⊆ R) (hgal : ∀ w, ∀ α ∈ RH, ρ (q w) α ∈ RH) (hneg : ∀ α ∈ RH, -α ∈ RH)
    (V : X → M) (hV : ∀ α ∈ R, ∀ β, IsPMConj q ρ β α → V β = V α) :
    ∏ α ∈ Λ with α ∈ RH, V α = ∏ β ∈ ΛH, V β := by
  classical
  have hex : ∀ β, ∃ α, β ∈ R → α ∈ Λ ∧ IsPMConj q ρ β α := fun β => by
    by_cases hβ : β ∈ R
    · obtain ⟨α, hα, h⟩ := hΛ.exists_rep hβ
      exact ⟨α, fun _ => ⟨hα, h⟩⟩
    · exact ⟨β, fun h => absurd h hβ⟩
  have hexH : ∀ β, ∃ α, β ∈ RH → α ∈ ΛH ∧ IsPMConj q ρ β α := fun β => by
    by_cases hβ : β ∈ RH
    · obtain ⟨α, hα, h⟩ := hΛH.exists_rep hβ
      exact ⟨α, fun _ => ⟨hα, h⟩⟩
    · exact ⟨β, fun h => absurd h hβ⟩
  choose i hi using hex
  choose j hj using hexH
  refine Finset.prod_nbij' j i ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.mem_filter] at hα
    exact (hj α hα.2).1
  · intro β hβ
    have hβRH : β ∈ RH := hΛH.subset hβ
    have h1 := hi β (hRH hβRH)
    rw [Finset.mem_filter]
    exact ⟨h1.1, h1.2.symm.mem hgal hneg hβRH⟩
  · intro α hα
    rw [Finset.mem_filter] at hα
    have h1 := hj α hα.2
    have h2 := hi (j α) (hRH (hΛH.subset h1.1))
    exact hΛ.eq_of_isPMConj (hΛ.subset hα.1) h2.1 hα.1 (h1.2.trans h2.2) (IsPMConj.refl α)
  · intro β hβ
    have hβRH : β ∈ RH := hΛH.subset hβ
    have h1 := hi β (hRH hβRH)
    have h2 := hj (i β) (h1.2.symm.mem hgal hneg hβRH)
    exact hΛH.eq_of_isPMConj hβRH h2.1 hβ (h1.2.trans h2.2) (IsPMConj.refl β)
  · intro α hα
    rw [Finset.mem_filter] at hα
    have h1 := hj α hα.2
    exact hV (j α) (hRH (hΛH.subset h1.1)) α h1.2

end PMConj

end Langlands.Endoscopy.TransferFactor

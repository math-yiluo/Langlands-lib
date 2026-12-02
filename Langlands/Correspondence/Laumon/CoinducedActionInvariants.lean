import Langlands.Correspondence.Laumon.CardinalSwanInduction
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction

/-!
# Invariants of a normal subgroup in a coinduced module

Let `j : H →* G` be a group homomorphism, `N` an action of `H` on an abelian group and
`CoInd N = coinducedAction j N` the action of `G` by right translation on the functions
`F : G → N` with `F (j h * g) = h • F g`. For a normal subgroup `Q` of `G` such that
`S = j(H) Q` has finite index, the `Q`-invariant functions are determined by their values at
representatives of the right cosets `S g`, and these values range exactly over the vectors of `N`
fixed by `j⁻¹ Q`. Hence

`|CoInd(N)^Q| = |N^{j⁻¹ Q}| ^ [G : j(H) Q]`.

This is the case of Mackey's formula for the restriction of an induced representation to a
normal subgroup that concerns invariants (Serre, *Linear Representations of Finite Groups*, §7.3,
Proposition 22), counted with cardinalities.
-/

noncomputable section

universe u v w

open CategoryTheory

namespace Langlands.Henniart.Laumon

namespace CoinducedInvariants

variable {G : Type u} {H : Type w} [Group G] [Group H] (j : H →* G)
  (N : Action AddCommGrpCat.{v} H)

/-- The action of a product on an action of a group on an abelian group, elementwise. -/
lemma ρ_mul_apply {Γ : Type*} [Group Γ] (M : Action AddCommGrpCat.{v} Γ) (a b : Γ) (m : M.V) :
    (M.ρ (a * b)).asHom.hom m = (M.ρ a).asHom.hom ((M.ρ b).asHom.hom m) := by
  rw [map_mul]
  rfl

variable (Q : Subgroup G) [hQ : Q.Normal]

omit hQ in
/-- Two decompositions `j h * q = j h' * q'` with `q, q' ∈ Q` act in the same way on the
vectors of `N` fixed by `j⁻¹ Q`. -/
lemma ρ_eq_of_mul_eq {h h' : H} {q q' : G} (hq : q ∈ Q) (hq' : q' ∈ Q)
    (he : j h * q = j h' * q') {n : N.V}
    (hn : ∀ x ∈ Q.comap j, (N.ρ x).asHom.hom n = n) :
    (N.ρ h).asHom.hom n = (N.ρ h').asHom.hom n := by
  have hm : h'⁻¹ * h ∈ Q.comap j := by
    have e : j (h'⁻¹ * h) = q' * q⁻¹ := by
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
    rw [Subgroup.mem_comap, e]
    exact Q.mul_mem hq' (Q.inv_mem hq)
  calc (N.ρ h).asHom.hom n = (N.ρ (h' * (h'⁻¹ * h))).asHom.hom n := by
        rw [mul_inv_cancel_left]
    _ = (N.ρ h').asHom.hom ((N.ρ (h'⁻¹ * h)).asHom.hom n) := ρ_mul_apply N _ _ n
    _ = (N.ρ h').asHom.hom n := by rw [hn _ hm]

/-- The right cosets `S g` of `S = j(H) Q`. -/
abbrev Cosets : Type u := Quotient (QuotientGroup.rightRel (j.range ⊔ Q))

/-- The chosen representative of the right coset of `g`. -/
abbrev rep (g : G) : G := (Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) g).out

/-- `g = j h * q * rep g` for some `h` and `q ∈ Q`. -/
lemma exists_decomposition (g : G) : ∃ h : H, ∃ q ∈ Q, j h * q * rep j Q g = g := by
  have hg : g * (rep j Q g)⁻¹ ∈ j.range ⊔ Q :=
    QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := QuotientGroup.rightRel _) g)
  obtain ⟨y, ⟨h, rfl⟩, q, hq, e⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  exact ⟨h, q, hq, by rw [e, inv_mul_cancel_right]⟩

/-- The `H`-component of the decomposition `g = j h * q * rep g`. -/
def decompH (g : G) : H := (exists_decomposition j Q g).choose

/-- The defining property of `decompH`. -/
lemma decompH_spec (g : G) : ∃ q ∈ Q, j (decompH j Q g) * q * rep j Q g = g :=
  (exists_decomposition j Q g).choose_spec

/-- The vectors of `N` fixed by `j⁻¹ Q`. -/
abbrev FixedComap : Type v := {n : N.V // ∀ x ∈ Q.comap j, (N.ρ x).asHom.hom n = n}

/-- The `Q`-invariant coinduced functions. -/
abbrev FixedCoind : Type (max u v) :=
  {F : coinducedSubgroup j N // ∀ g ∈ Q, ((coinducedAction j N).ρ g).asHom.hom F = F}

variable {j N Q}

omit hQ in
/-- A `Q`-invariant coinduced function is invariant under right translation by `Q`. -/
lemma FixedCoind.apply_mul (F : FixedCoind j N Q) (x : G) {q : G} (hq : q ∈ Q) :
    F.1.1 (x * q) = F.1.1 x := by
  have := congrArg (fun F' : coinducedSubgroup j N ↦ F'.1 x) (F.2 q hq)
  exact this

/-- A `Q`-invariant coinduced function satisfies `F g = h • F (rep g)` for the decomposition
`g = j h * q * rep g`. -/
lemma FixedCoind.apply_eq (F : FixedCoind j N Q) (g : G) :
    F.1.1 g = (N.ρ (decompH j Q g)).asHom.hom (F.1.1 (rep j Q g)) := by
  obtain ⟨q, hq, e⟩ := decompH_spec j Q g
  conv_lhs => rw [← e]
  rw [mul_assoc, F.1.2]
  congr 1
  have : q * rep j Q g = rep j Q g * ((rep j Q g)⁻¹ * q * rep j Q g) := by group
  rw [this, F.apply_mul _ (hQ.conj_mem' q hq _)]

/-- The value of a `Q`-invariant coinduced function at a representative is fixed by
`j⁻¹ Q`. -/
lemma FixedCoind.apply_rep_mem (F : FixedCoind j N Q) (g : G) :
    ∀ x ∈ Q.comap j, (N.ρ x).asHom.hom (F.1.1 g) = F.1.1 g := by
  intro x hx
  rw [← F.1.2]
  have : j x * g = g * (g⁻¹ * j x * g) := by group
  rw [this, F.apply_mul _ (hQ.conj_mem' _ hx _)]

/-- Restriction of a `Q`-invariant coinduced function to the chosen representatives. -/
def restrictReps (F : FixedCoind j N Q) : Cosets j Q → FixedComap j N Q :=
  fun c ↦ ⟨F.1.1 c.out, F.apply_rep_mem c.out⟩

omit hQ in
/-- Elements in the same right coset of `j(H) Q` have the same representative. -/
lemma rep_mk_eq_of_rel {g g' : G} (h : g' * g⁻¹ ∈ j.range ⊔ Q) : rep j Q g' = rep j Q g := by
  unfold rep
  congr 1
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  have := (j.range ⊔ Q).inv_mem h
  rwa [mul_inv_rev, inv_inv] at this

/-- The coinduced function with prescribed values at the representatives. -/
def extendReps (a : Cosets j Q → FixedComap j N Q) : FixedCoind j N Q :=
  ⟨⟨fun g ↦ (N.ρ (decompH j Q g)).asHom.hom
      (a (Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) g)).1, by
    intro h₀ g
    have hc : Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) (j h₀ * g) =
        Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) g := by
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact Subgroup.mem_sup_left (j.range.inv_mem ⟨h₀, rfl⟩)
    simp only
    rw [hc, ← ρ_mul_apply]
    obtain ⟨q₁, hq₁, e₁⟩ := decompH_spec j Q (j h₀ * g)
    obtain ⟨q₂, hq₂, e₂⟩ := decompH_spec j Q g
    have hr : rep j Q (j h₀ * g) = rep j Q g := by
      unfold rep
      rw [hc]
    rw [hr] at e₁
    refine ρ_eq_of_mul_eq j N Q hq₁ hq₂ ?_ (a _).2
    rw [map_mul, mul_assoc]
    apply mul_right_cancel (b := rep j Q g)
    rw [e₁, mul_assoc (j h₀), e₂]⟩, by
    intro q₀ hq₀
    apply Subtype.ext
    funext g
    change (N.ρ (decompH j Q (g * q₀))).asHom.hom
        (a (Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) (g * q₀))).1 =
      (N.ρ (decompH j Q g)).asHom.hom (a (Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) g)).1
    have hmem : g * (g * q₀)⁻¹ ∈ j.range ⊔ Q := by
      rw [mul_inv_rev, ← mul_assoc]
      exact Subgroup.mem_sup_right (hQ.conj_mem _ (Q.inv_mem hq₀) g)
    have hc : Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) (g * q₀) =
        Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) g :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr hmem)
    rw [hc]
    obtain ⟨q₁, hq₁, e₁⟩ := decompH_spec j Q (g * q₀)
    obtain ⟨q₂, hq₂, e₂⟩ := decompH_spec j Q g
    have hr : rep j Q (g * q₀) = rep j Q g := by
      unfold rep
      rw [hc]
    rw [hr] at e₁
    set r := rep j Q g
    refine ρ_eq_of_mul_eq j N Q hq₁ (q' := q₂ * (r * q₀ * r⁻¹))
      (Q.mul_mem hq₂ (hQ.conj_mem _ hq₀ r)) ?_ (a _).2
    apply mul_right_cancel (b := r)
    rw [e₁]
    conv_lhs => rw [← e₂]
    group⟩

/-- The values of `extendReps a` at the representatives are those of `a`. -/
lemma restrictReps_extendReps (a : Cosets j Q → FixedComap j N Q) :
    restrictReps (extendReps a) = a := by
  funext c
  apply Subtype.ext
  change (N.ρ (decompH j Q c.out)).asHom.hom
      (a (Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) c.out)).1 = (a c).1
  have hc : Quotient.mk (QuotientGroup.rightRel (j.range ⊔ Q)) c.out = c := Quotient.out_eq c
  obtain ⟨q, hq, e⟩ := decompH_spec j Q c.out
  have hr : rep j Q c.out = c.out := by
    unfold rep
    rw [hc]
  rw [hr] at e
  rw [hc]
  have hmem : decompH j Q c.out ∈ Q.comap j := by
    have : j (decompH j Q c.out) = q⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      simpa using e
    rw [Subgroup.mem_comap, this]
    exact Q.inv_mem hq
  exact (a c).2 _ hmem

/-- A `Q`-invariant coinduced function is determined by its values at the representatives. -/
lemma restrictReps_injective : Function.Injective (restrictReps (j := j) (N := N) (Q := Q)) := by
  intro F F' hFF'
  apply Subtype.ext
  apply Subtype.ext
  funext g
  rw [F.apply_eq, F'.apply_eq]
  congr 1
  exact congrArg Subtype.val (congrFun hFF' _)

/-- Restriction to the representatives is a bijection. -/
lemma restrictReps_bijective : Function.Bijective (restrictReps (j := j) (N := N) (Q := Q)) :=
  ⟨restrictReps_injective, fun a ↦ ⟨extendReps a, restrictReps_extendReps a⟩⟩

omit hQ in
/-- The number of right cosets of `S` is its index. -/
lemma natCard_cosets : Nat.card (Cosets j Q) = (j.range ⊔ Q).index := by
  rw [Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel _)

end CoinducedInvariants

open CoinducedInvariants in
/-- **Invariants of a normal subgroup in a coinduced module.** For `j : H →* G`, an action `N`
of `H` on an abelian group and a normal subgroup `Q` of `G` such that `j(H) Q` has finite index,
`|CoInd(N)^Q| = |N^{j⁻¹ Q}| ^ [G : j(H) Q]`. -/
theorem natCard_invariants_coinducedAction {G : Type u} {H : Type w} [Group G] [Group H]
    (j : H →* G) (N : Action AddCommGrpCat.{v} H) (Q : Subgroup G) [Q.Normal]
    [(j.range ⊔ Q).FiniteIndex] :
    Nat.card {F : (coinducedAction j N).V //
        ∀ g ∈ Q, ((coinducedAction j N).ρ g).asHom.hom F = F} =
      Nat.card {n : N.V // ∀ x ∈ Q.comap j, (N.ρ x).asHom.hom n = n} ^
        (j.range ⊔ Q).index := by
  have : Finite (Cosets j Q) :=
    Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm
  rw [← natCard_cosets, ← Nat.card_fun]
  exact Nat.card_eq_of_bijective _ restrictReps_bijective

end Langlands.Henniart.Laumon

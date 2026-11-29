import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Divisible
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Twisting a representation to kill a finite-index normal subgroup

Let `G` be a group, `Z ≤ G` a subgroup containing every commutator, and `N ⊴ G` a normal subgroup
of finite index. A finite-dimensional representation `ρ` of `G` over an algebraically closed field
of characteristic zero which is trivial on `N ⊓ Z` has a "model" `σ` of the same dimension which is
trivial on `N` and has, for every subgroup `H ≤ Z`, a space of `H`-fixed vectors of the same
dimension as that of `ρ`.
-/

noncomputable section

namespace Langlands.CommutatorTwistModel

open Module

section Finite

variable {G : Type*} [Group G] {M : Type*} [Monoid M]

/-- A monoid homomorphism trivial on `N ⊓ Z`, for `N` normal of finite index, has finite image
on `Z`. -/
theorem finite_range_comp_subtype (f : G →* M) (Z N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hf : ∀ x ∈ N, x ∈ Z → f x = 1) : (Set.range (f.comp Z.subtype)).Finite := by
  have hker : N.subgroupOf Z ≤ (f.comp Z.subtype).ker := by
    intro z hz
    rw [Subgroup.mem_subgroupOf] at hz
    exact hf z hz z.2
  have : Finite (Z ⧸ N.subgroupOf Z) := Subgroup.finite_quotient_of_finiteIndex
  have hrange : Set.range (f.comp Z.subtype) ⊆
      Set.range (QuotientGroup.lift (N.subgroupOf Z) (f.comp Z.subtype) hker) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨QuotientGroup.mk z, rfl⟩
  exact (Set.finite_range _).subset hrange

end Finite

section Averaging

variable {E : Type*} [Field E] [CharZero E] {H : Type*} [Group H]
  {V : Type*} [AddCommGroup V] [Module E V]

/-- Averaging over a finite image: every invariant vector of the quotient by a stable subspace
lifts to an invariant vector. -/
theorem exists_invariant_lift (ρ : Representation E H V) (hfin : (Set.range ρ).Finite)
    (U : Submodule E V) (hU : ∀ h, U ≤ U.comap (ρ h)) (q : V ⧸ U)
    (hq : q ∈ (ρ.quotient U hU).invariants) :
    ∃ v ∈ ρ.invariants, U.mkQ v = q := by
  obtain ⟨v, rfl⟩ := U.mkQ_surjective q
  set S := hfin.toFinset with hS
  have hmem : ∀ s, s ∈ S ↔ ∃ h, ρ h = s := fun s => by simp [S]
  have hcard : (S.card : E) ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, (hmem 1).mpr ⟨1, map_one ρ⟩⟩
    exact_mod_cast this.ne'
  refine ⟨(S.card : E)⁻¹ • ∑ s ∈ S, s v, ?_, ?_⟩
  · intro h
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_nbij' (fun s => ρ h * s) (fun s => ρ h⁻¹ * s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨g, rfl⟩ := (hmem s).mp hs
      exact (hmem _).mpr ⟨h * g, map_mul ρ h g⟩
    · intro s hs
      obtain ⟨g, rfl⟩ := (hmem s).mp hs
      exact (hmem _).mpr ⟨h⁻¹ * g, map_mul ρ h⁻¹ g⟩
    · intro s _
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · intro s _
      simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    · intro s _
      rfl
  · rw [map_smul, map_sum]
    have : ∀ s ∈ S, U.mkQ (s v) = U.mkQ v := by
      intro s hs
      obtain ⟨g, rfl⟩ := (hmem s).mp hs
      exact hq g
    rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul E, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]

/-- For a representation with finite image over a field of characteristic zero, taking invariants
is additive on a stable subspace and its quotient. -/
theorem finrank_invariants_eq_add [FiniteDimensional E V] (ρ : Representation E H V)
    (hfin : (Set.range ρ).Finite) (U : Submodule E V) (hU : ∀ h, U ≤ U.comap (ρ h)) :
    finrank E ρ.invariants =
      finrank E (ρ.subrepresentation U hU).invariants +
        finrank E (ρ.quotient U hU).invariants := by
  let f : ρ.invariants →ₗ[E] V ⧸ U := U.mkQ ∘ₗ ρ.invariants.subtype
  have hrange : LinearMap.range f = (ρ.quotient U hU).invariants := by
    ext q
    constructor
    · rintro ⟨v, rfl⟩ h
      simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        Representation.quotient_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
      rw [v.2 h]
    · intro hq
      obtain ⟨v, hv, rfl⟩ := exists_invariant_lift ρ hfin U hU q hq
      exact ⟨⟨v, hv⟩, rfl⟩
  have hker : finrank E (LinearMap.ker f) = finrank E (ρ.subrepresentation U hU).invariants := by
    let e : LinearMap.ker f ≃ₗ[E] (ρ.subrepresentation U hU).invariants :=
      { toFun := fun x => ⟨⟨x.1.1, by
            have h0 : U.mkQ (x.1 : V) = 0 := LinearMap.mem_ker.mp x.2
            exact (Submodule.Quotient.mk_eq_zero U).mp h0⟩, fun h => by
            ext
            exact x.1.2 h⟩
        invFun := fun y => ⟨⟨y.1.1, fun h => by
            have := y.2 h
            exact congrArg Subtype.val this⟩, by
            simp [f, Submodule.Quotient.mk_eq_zero]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  rw [← hker, ← hrange, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker f).symm

end Averaging

section Twist

variable {E : Type*} [Field E] {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module E V]

/-- The twist `g ↦ ψ g • ρ g` of a representation by a character `ψ : G →* Eˣ`. -/
def twist (ψ : G →* Eˣ) (ρ : Representation E G V) : Representation E G V where
  toFun g := ((ψ g : Eˣ) : E) • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

@[simp]
theorem twist_apply (ψ : G →* Eˣ) (ρ : Representation E G V) (g : G) :
    twist ψ ρ g = ((ψ g : Eˣ) : E) • ρ g := rfl

variable {W : Type*} [AddCommGroup W] [Module E W]

/-- The invariants of a product of representations are the product of the invariants. -/
theorem finrank_prod_invariants [FiniteDimensional E V] [FiniteDimensional E W]
    (ρ : Representation E G V) (σ : Representation E G W) :
    finrank E (ρ.prod σ).invariants = finrank E ρ.invariants + finrank E σ.invariants := by
  let e : (ρ.prod σ).invariants ≃ₗ[E] ρ.invariants × σ.invariants :=
    { toFun := fun x => (⟨x.1.1, fun g => congrArg Prod.fst (x.2 g)⟩,
        ⟨x.1.2, fun g => congrArg Prod.snd (x.2 g)⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), fun g => Prod.ext (y.1.2 g) (y.2.2 g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod]

end Twist

section Character

variable {E : Type*} [Field E] [IsAlgClosed E]

/-- The unit group of an algebraically closed field, written additively, is divisible. -/
abbrev divisibleBy_additive_units : DivisibleBy (Additive Eˣ) ℤ := by
  letI : RootableBy Eˣ ℕ := rootableByOfPowLeftSurj _ _ fun {n} hn u => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : E) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact u.ne_zero (by rw [← hz, zero_pow hn])
    exact ⟨Units.mk0 z hz0, Units.ext (by simp [hz])⟩
  letI : RootableBy Eˣ ℤ := Group.rootableByIntOfRootableByNat _
  exact divisibleByOfSMulRightSurj _ _ fun {n} hn a =>
    ⟨Additive.ofMul (RootableBy.root (Additive.toMul a) n), by
      simp only [← ofMul_zpow, RootableBy.root_cancel _ hn, ofMul_toMul]⟩

variable {G : Type*} [Group G]

/-- A subgroup containing every commutator is normal. -/
theorem normal_of_commutator_mem (Z : Subgroup G) (hZ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ Z) :
    Z.Normal :=
  ⟨fun z hz g => by
    have := Z.mul_mem (hZ g z) hz
    simpa [mul_assoc] using this⟩

/-- **Extension of characters.** Let `Z ≤ G` contain every commutator and let `N ≤ G`. A
character of `N` with values in the units of an algebraically closed field, trivial on `N ⊓ Z`,
extends to a character of `G` trivial on `Z`. -/
theorem exists_extend_character (Z N : Subgroup G) (hZ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ Z)
    (c : N →* Eˣ) (hc : ∀ n : N, (n : G) ∈ Z → c n = 1) :
    ∃ ψ : G →* Eˣ, (∀ n : N, ψ n = c n) ∧ ∀ z ∈ Z, ψ z = 1 := by
  have := normal_of_commutator_mem Z hZ
  let _ : CommGroup (G ⧸ Z) :=
    { (inferInstance : Group (G ⧸ Z)) with
      mul_comm := fun a b => by
        induction a using QuotientGroup.induction_on with | H a => ?_
        induction b using QuotientGroup.induction_on with | H b => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := hZ b⁻¹ a⁻¹
        simpa [mul_assoc] using this }
  let f : N →* G ⧸ Z := (QuotientGroup.mk' Z).comp N.subtype
  have hker : f.rangeRestrict.ker ≤ c.ker := by
    intro n hn
    rw [MonoidHom.mem_ker] at hn ⊢
    apply hc
    have : f n = 1 := congrArg Subtype.val hn
    simpa [f, QuotientGroup.eq_one_iff] using this
  let cbar : f.range →* Eˣ :=
    f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨c, hker⟩
  have hcbar : ∀ n : N, cbar (f.rangeRestrict n) = c n := fun n =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ n
  let _ := divisibleBy_additive_units (E := E)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Eˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive f.range.subtype) Subtype.val_injective (MonoidHom.toAdditive cbar)
  let ψ' : G ⧸ Z →* Eˣ := MonoidHom.toAdditive.symm h
  refine ⟨ψ'.comp (QuotientGroup.mk' Z), fun n => ?_, fun z hz => ?_⟩
  · have := DFunLike.congr_fun hh (Additive.ofMul (f.rangeRestrict n))
    rw [← hcbar n]
    exact congrArg Additive.toMul this
  · simp [(QuotientGroup.eq_one_iff z).mpr hz]

end Character

section Transport

variable {E : Type*} [Field E] {H : Type*} [Group H]
  {V : Type*} [AddCommGroup V] [Module E V] {W : Type*} [AddCommGroup W] [Module E W]

/-- Transport of a representation along a linear equivalence. -/
def transport (e : W ≃ₗ[E] V) (σ : Representation E H W) : Representation E H V where
  toFun g := e.toLinearMap ∘ₗ σ g ∘ₗ e.symm.toLinearMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp]
theorem transport_apply (e : W ≃ₗ[E] V) (σ : Representation E H W) (g : H) (v : V) :
    transport e σ g v = e (σ g (e.symm v)) := rfl

/-- Transport along a linear equivalence preserves the dimension of the invariants. -/
theorem finrank_invariants_transport (e : W ≃ₗ[E] V) (σ : Representation E H W) :
    finrank E (transport e σ).invariants = finrank E σ.invariants := by
  let f : (transport e σ).invariants ≃ₗ[E] σ.invariants :=
    { toFun := fun x => ⟨e.symm x.1, fun h => by
          have := congrArg e.symm (x.2 h)
          simpa using this⟩
      invFun := fun y => ⟨e y.1, fun h => by simp [y.2 h]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      left_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun _ => Subtype.ext (e.symm_apply_apply _) }
  exact f.finrank_eq

end Transport

section Model

universe u

variable {E : Type*} [Field E] [IsAlgClosed E] {G : Type*} [Group G]
  {V : Type u} [AddCommGroup V] [Module E V]

omit [IsAlgClosed E] in
/-- If `ρ` is trivial on `N ⊓ Z`, where `N` is normal and `Z` contains every commutator, then
`ρ n` commutes with every `ρ g` for `n ∈ N`. -/
theorem commute_of_mem (Z N : Subgroup G) [N.Normal] (hZ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ Z)
    (ρ : Representation E G V) (hρ : ∀ x ∈ N, x ∈ Z → ρ x = 1) {n : G} (hn : n ∈ N) (g : G) :
    ρ n * ρ g = ρ g * ρ n := by
  have hmem : n * g * n⁻¹ * g⁻¹ ∈ N := by
    have : g * n⁻¹ * g⁻¹ ∈ N := ‹N.Normal›.conj_mem _ (N.inv_mem hn) g
    simpa [mul_assoc] using N.mul_mem hn this
  have h1 := hρ _ hmem (hZ n g)
  rw [← map_mul, ← map_mul]
  have : n * g = (n * g * n⁻¹ * g⁻¹) * (g * n) := by group
  rw [this, map_mul, h1, one_mul]

/-- **Schur's lemma for a minimal stable subspace.** An endomorphism commuting with the action and
preserving a minimal nonzero stable subspace `U` acts on `U` by a scalar. -/
theorem exists_smul_of_minimal [FiniteDimensional E V] (ρ : Representation E G V)
    (U : Submodule E V) (hU : ∀ g, U ≤ U.comap (ρ g)) (hU0 : U ≠ ⊥)
    (hmin : ∀ U' : Submodule E V, (∀ g, U' ≤ U'.comap (ρ g)) → U' ≤ U → U' ≠ ⊥ → U' = U)
    (T : Module.End E V) (hTU : ∀ u ∈ U, T u ∈ U) (hT : ∀ g, T * ρ g = ρ g * T) :
    ∃ c : E, ∀ u ∈ U, T u = c • u := by
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T.restrict hTU)
  obtain ⟨u₀, hu₀⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  let U' : Submodule E V := U ⊓ LinearMap.ker (T - c • LinearMap.id)
  have hker : ∀ v, v ∈ LinearMap.ker (T - c • LinearMap.id) ↔ T v = c • v := fun v => by
    simp [sub_eq_zero]
  have hU'stable : ∀ g, U' ≤ U'.comap (ρ g) := by
    intro g v hv
    have hv2 : T v = c • v := (hker v).mp hv.2
    refine ⟨hU g hv.1, (hker _).mpr ?_⟩
    rw [← Module.End.mul_apply, hT g, Module.End.mul_apply, hv2, map_smul]
  have hU'ne : U' ≠ ⊥ := by
    intro hbot
    have hmem : (u₀ : V) ∈ U' := by
      refine ⟨u₀.2, (hker _).mpr ?_⟩
      exact congrArg Subtype.val hu₀.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hmem
    exact hu₀.2 (Subtype.ext hmem)
  have hU'U := hmin U' hU'stable inf_le_left hU'ne
  intro u hu
  rw [← hU'U] at hu
  exact (hker u).mp hu.2

variable [CharZero E]

/-- The model theorem `exists_model`, stated for spaces of a given dimension `d` so that it is
proved by strong induction on `d`. -/
theorem exists_model_of_finrank_eq (Z N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hZ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ Z) (d : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module E V] [FiniteDimensional E V],
      finrank E V = d → ∀ ρ : Representation E G V, (∀ x ∈ N, x ∈ Z → ρ x = 1) →
      ∃ σ : Representation E G V, (∀ n ∈ N, σ n = 1) ∧
        ∀ H : Subgroup G, H ≤ Z →
          finrank E (Representation.invariants (σ.comp H.subtype)) =
            finrank E (Representation.invariants (ρ.comp H.subtype)) := by
  classical
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hd ρ hρ
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨ρ, fun n _ => LinearMap.ext fun v => Subsingleton.elim _ _, fun _ _ => rfl⟩
  -- a nonzero stable subspace of minimal dimension
  have hex : ∃ k, ∃ U : Submodule E V, (∀ g, U ≤ U.comap (ρ g)) ∧ U ≠ ⊥ ∧ finrank E U = k :=
    ⟨_, ⊤, fun g => le_top, top_ne_bot, rfl⟩
  obtain ⟨U, hU, hU0, hUk⟩ := Nat.find_spec hex
  have hmin : ∀ U' : Submodule E V, (∀ g, U' ≤ U'.comap (ρ g)) → U' ≤ U → U' ≠ ⊥ → U' = U := by
    intro U' hU' hle hne
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [hUk]
    exact Nat.find_min' hex ⟨U', hU', hne, rfl⟩
  -- `N` acts on `U` by a character
  have hscalar : ∀ n : N, ∃ c : E, ∀ u ∈ U, ρ n u = c • u := fun n =>
    exists_smul_of_minimal ρ U hU hU0 hmin (ρ n) (fun u hu => hU n hu)
      (commute_of_mem Z N hZ ρ hρ n.2)
  choose c hc using hscalar
  obtain ⟨u₀, hu₀U, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have huniq : ∀ a b : E, a • u₀ = b • u₀ → a = b := fun a b h => smul_left_injective E hu₀ h
  let cm : N →* E :=
    { toFun := c
      map_one' := huniq _ _ (by rw [← hc 1 u₀ hu₀U, one_smul]; simp)
      map_mul' := fun n m => huniq _ _ (by
        rw [← hc (n * m) u₀ hu₀U, Subgroup.coe_mul, map_mul, Module.End.mul_apply,
          hc m u₀ hu₀U, map_smul, hc n u₀ hu₀U, smul_smul, mul_comm]) }
  let cu : N →* Eˣ := cm.toHomUnits
  have hcu : ∀ n : N, ((cu n : Eˣ) : E) = c n := fun n => rfl
  have hcu1 : ∀ n : N, (n : G) ∈ Z → cu n = 1 := fun n hnZ => Units.ext (huniq _ _ (by
    rw [hcu, ← hc n u₀ hu₀U, hρ n n.2 hnZ, Units.val_one, one_smul]; rfl))
  obtain ⟨ψ, hψN, hψZ⟩ := exists_extend_character Z N hZ cu hcu1
  -- the twisted subrepresentation
  let σU : Representation E G U := twist ψ⁻¹ (ρ.subrepresentation U hU)
  have hσUN : ∀ n ∈ N, σU n = 1 := by
    intro n hn
    ext u
    have h1 := hc ⟨n, hn⟩ u u.2
    have h2 := hψN ⟨n, hn⟩
    simp only [σU, twist_apply, MonoidHom.inv_apply, LinearMap.smul_apply,
      Representation.subrepresentation_apply, Submodule.coe_smul, LinearMap.coe_restrict_apply,
      Module.End.one_apply]
    rw [h1, smul_smul, h2, ← hcu ⟨n, hn⟩, Units.inv_mul, one_smul]
  have hσUZ : ∀ H : Subgroup G, H ≤ Z →
      σU.comp H.subtype = (ρ.subrepresentation U hU).comp H.subtype := by
    intro H hHZ
    ext h u
    simp [σU, hψZ h (hHZ h.2)]
  -- the quotient, by induction
  have hlt : finrank E (V ⧸ U) < d := by
    have := Submodule.finrank_quotient_add_finrank U
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU0
    have : 0 < finrank E U := Module.finrank_pos
    omega
  obtain ⟨σQ, hσQN, hσQ⟩ := ih _ hlt rfl (ρ.quotient U hU) (by
    intro x hx hxZ
    ext v
    simp [hρ x hx hxZ])
  -- assemble
  have hdim : finrank E (U × (V ⧸ U)) = finrank E V := by
    rw [Module.finrank_prod, add_comm]
    exact Submodule.finrank_quotient_add_finrank U
  let e : (U × (V ⧸ U)) ≃ₗ[E] V := LinearEquiv.ofFinrankEq _ _ hdim
  refine ⟨transport e (σU.prod σQ), fun n hn => ?_, fun H hHZ => ?_⟩
  · ext v
    simp [hσUN n hn, hσQN n hn]
  · have hfinZ := finite_range_comp_subtype ρ Z N hρ
    have hfin : (Set.range (ρ.comp H.subtype)).Finite := hfinZ.subset (by
      rintro _ ⟨h, rfl⟩
      exact ⟨⟨h, hHZ h.2⟩, rfl⟩)
    have hadd := finrank_invariants_eq_add (ρ.comp H.subtype) hfin U (fun h => hU h)
    have e1 : finrank E (Representation.subrepresentation (ρ.comp H.subtype) U
        (fun h => hU h)).invariants =
        finrank E (Representation.invariants ((ρ.subrepresentation U hU).comp H.subtype)) := rfl
    have e2 : finrank E (Representation.quotient (ρ.comp H.subtype) U (fun h => hU h)).invariants =
        finrank E (Representation.invariants ((ρ.quotient U hU).comp H.subtype)) := rfl
    have t1 : (transport e (σU.prod σQ)).comp H.subtype =
        transport e (Representation.prod (σU.comp H.subtype) (σQ.comp H.subtype)) :=
      MonoidHom.ext fun _ => rfl
    rw [hadd, e1, e2, ← hσQ H hHZ, ← hσUZ H hHZ, t1, finrank_invariants_transport,
      finrank_prod_invariants]

/-- **Finite-image models.** Let `G` be a group, `Z ≤ G` a subgroup containing every commutator,
and `N ⊴ G` a normal subgroup of finite index. Every finite-dimensional representation `ρ` of `G`
over an algebraically closed field of characteristic zero which is trivial on `N ⊓ Z` has, on the
same space, a model `σ` trivial on `N` such that every subgroup `H ≤ Z` has fixed spaces of the
same dimension for `σ` and for `ρ`. -/
theorem exists_model (Z N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (hZ : ∀ g h : G, g * h * g⁻¹ * h⁻¹ ∈ Z) [FiniteDimensional E V]
    (ρ : Representation E G V) (hρ : ∀ x ∈ N, x ∈ Z → ρ x = 1) :
    ∃ σ : Representation E G V, (∀ n ∈ N, σ n = 1) ∧
      ∀ H : Subgroup G, H ≤ Z →
        finrank E (Representation.invariants (σ.comp H.subtype)) =
            finrank E (Representation.invariants (ρ.comp H.subtype)) :=
  exists_model_of_finrank_eq Z N hZ _ rfl ρ hρ

end Model

end Langlands.CommutatorTwistModel

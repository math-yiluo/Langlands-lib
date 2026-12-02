import Langlands.Group.CharacterAnnihilator
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Characters through a surjection onto an abelian group, and characters of vector spaces

* `quotientMulEquivOfKer`: a surjective homomorphism `φ : H → M` with kernel `N` induces
  `H ⧸ N ≃* M`, sending the class of `g` to `φ g`.
* `characterPullbackEquiv`: for a surjective homomorphism `φ : H → Q` onto an abelian group with
  kernel `N`, composition with `φ` is an isomorphism from the additive characters of `Q` onto the
  characters `H → ℂˣ` trivial on `N`.
* `bijective_compAddMonoidHom_dual`: for a nontrivial additive character `ψ` of a finite field
  `k` and a finite-dimensional `k`-vector space `V`, every additive character of `V` is `ψ ∘ λ`
  for a unique linear form `λ`; `bijective_compAddMonoidHom_linearMap` is the same statement for
  linear forms over a ring `R` mapping onto `k`.
* `bijective_compAddMonoidHom_addEquiv`: composition with an additive isomorphism is a bijection
  between groups of additive characters.
-/

noncomputable section

open Function

namespace Langlands.HarishChandraSchwartz

/-! ### Quotients by kernels -/

/-- A surjective homomorphism `φ : H → M` with kernel `N` induces `H ⧸ N ≃* M`. -/
@[to_additive /-- A surjective additive homomorphism `φ : H → M` with kernel `N` induces
`H ⧸ N ≃+ M`. -/]
def quotientMulEquivOfKer {H M : Type*} [Group H] [Group M] (φ : H →* M) (hφ : Surjective φ)
    {N : Subgroup H} [N.Normal] (hN : φ.ker = N) : H ⧸ N ≃* M :=
  (QuotientGroup.quotientMulEquivOfEq hN.symm).trans (QuotientGroup.quotientKerEquivOfSurjective φ hφ)

@[to_additive (attr := simp)]
theorem quotientMulEquivOfKer_mk {H M : Type*} [Group H] [Group M] (φ : H →* M)
    (hφ : Surjective φ) {N : Subgroup H} [N.Normal] (hN : φ.ker = N) (g : H) :
    quotientMulEquivOfKer φ hφ hN (g : H ⧸ N) = φ g :=
  rfl

/-! ### Pulling back additive characters along a surjection -/

section Pullback

variable {H : Type*} [Group H] {Q : Type*} [AddCommGroup Q]

/-- The character `g ↦ ψ(φ g)` of `H` with values in `ℂˣ`, for `φ : H → Q` (written
multiplicatively) and an additive character `ψ` of `Q`. -/
def characterPullback (φ : H →* Multiplicative Q) (ψ : AddChar Q ℂ) : H →* ℂˣ :=
  ψ.toMonoidHom.toHomUnits.comp φ

@[simp]
theorem coe_characterPullback_apply (φ : H →* Multiplicative Q) (ψ : AddChar Q ℂ) (g : H) :
    ((characterPullback φ ψ g : ℂˣ) : ℂ) = ψ (Multiplicative.toAdd (φ g)) :=
  rfl

theorem characterPullback_mem (φ : H →* Multiplicative Q) (ψ : AddChar Q ℂ) :
    characterPullback φ ψ ∈ characterAnnihilator φ.ker := by
  intro k hk
  apply Units.ext
  rw [coe_characterPullback_apply, MonoidHom.mem_ker.1 hk, toAdd_one, AddChar.map_zero_eq_one,
    Units.val_one]

/-- Composition with `φ`, as a homomorphism from the additive characters of `Q` to the
characters of `H` trivial on `N = ker φ`. -/
def characterPullbackHom (φ : H →* Multiplicative Q) {N : Subgroup H} (hN : φ.ker = N) :
    AddChar Q ℂ →* characterAnnihilator N where
  toFun ψ := ⟨characterPullback φ ψ, hN ▸ characterPullback_mem φ ψ⟩
  map_one' := by
    refine Subtype.ext (MonoidHom.ext fun g => Units.ext ?_)
    simp
  map_mul' ψ ψ' := by
    refine Subtype.ext (MonoidHom.ext fun g => Units.ext ?_)
    simp

@[simp]
theorem characterPullbackHom_apply (φ : H →* Multiplicative Q) {N : Subgroup H}
    (hN : φ.ker = N) (ψ : AddChar Q ℂ) (g : H) :
    (((characterPullbackHom φ hN ψ : H →* ℂˣ) g : ℂˣ) : ℂ) = ψ (Multiplicative.toAdd (φ g)) :=
  rfl

theorem characterPullbackHom_bijective (φ : H →* Multiplicative Q) (hφ : Surjective φ)
    {N : Subgroup H} (hN : φ.ker = N) : Bijective (characterPullbackHom φ hN) := by
  refine ⟨fun ψ ψ' h => DFunLike.ext _ _ fun q => ?_, fun χ => ?_⟩
  · obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd q)
    have h' := congrArg (fun χ : characterAnnihilator N => (((χ : H →* ℂˣ) g : ℂˣ) : ℂ)) h
    simpa [hg] using h'
  · have hker : φ.ker ≤ (χ : H →* ℂˣ).ker := fun k hk =>
      MonoidHom.mem_ker.2 (χ.2 k (hN ▸ hk))
    let χbar : Multiplicative Q →* ℂˣ := φ.liftOfSurjective hφ ⟨(χ : H →* ℂˣ), hker⟩
    refine ⟨AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp χbar),
      Subtype.ext (MonoidHom.ext fun g => Units.ext ?_)⟩
    rw [characterPullbackHom_apply, AddChar.toMonoidHomEquiv_symm_apply, MonoidHom.comp_apply,
      ofAdd_toAdd, Units.coeHom_apply]
    exact congrArg Units.val (φ.liftOfRightInverse_comp_apply (Function.surjInv hφ)
      (Function.rightInverse_surjInv hφ) ⟨(χ : H →* ℂˣ), hker⟩ g)

/-- For a surjective homomorphism `φ : H → Q` onto an abelian group with kernel `N`, `ψ ↦ ψ ∘ φ`
is an isomorphism from the additive characters of `Q` onto the characters of `H` trivial
on `N`. -/
def characterPullbackEquiv (φ : H →* Multiplicative Q) (hφ : Surjective φ) {N : Subgroup H}
    (hN : φ.ker = N) : AddChar Q ℂ ≃* characterAnnihilator N :=
  MulEquiv.ofBijective (characterPullbackHom φ hN) (characterPullbackHom_bijective φ hφ hN)

@[simp]
theorem characterPullbackEquiv_apply (φ : H →* Multiplicative Q) (hφ : Surjective φ)
    {N : Subgroup H} (hN : φ.ker = N) (ψ : AddChar Q ℂ) (g : H) :
    (((characterPullbackEquiv φ hφ hN ψ : H →* ℂˣ) g : ℂˣ) : ℂ) =
      ψ (Multiplicative.toAdd (φ g)) :=
  rfl

end Pullback

/-! ### Additive characters of a vector space over a finite field -/

section Dual

variable {k V : Type*} [Field k] [Finite k] [AddCommGroup V] [Module k V]

omit [Finite k] in
/-- For a nontrivial additive character `ψ` of a field `k`, the map `λ ↦ ψ ∘ λ` on linear forms
of a `k`-vector space is injective. -/
theorem injective_compAddMonoidHom_dual (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    Injective fun l : Module.Dual k V => ψ.compAddMonoidHom (l : V →+ k) := by
  intro l l' h
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, l v ≠ l' v := by
    by_contra hall
    push Not at hall
    exact hne (LinearMap.ext hall)
  have hc : l v - l' v ≠ 0 := sub_ne_zero.2 hv
  apply hψ
  refine DFunLike.ext _ _ fun t => ?_
  have hw : ψ (l ((t / (l v - l' v)) • v)) = ψ (l' ((t / (l v - l' v)) • v)) :=
    DFunLike.congr_fun h _
  have ht : l ((t / (l v - l' v)) • v) - l' ((t / (l v - l' v)) • v) = t := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, div_mul_cancel₀ _ hc]
  have hne0 : ψ (l' ((t / (l v - l' v)) • v)) ≠ 0 := by
    intro h0
    have h1 := AddChar.map_add_eq_mul ψ (l' ((t / (l v - l' v)) • v))
      (-l' ((t / (l v - l' v)) • v))
    rw [add_neg_cancel, AddChar.map_zero_eq_one, h0, zero_mul] at h1
    exact one_ne_zero h1
  rw [AddChar.one_apply, ← ht]
  apply mul_right_cancel₀ hne0
  rw [← AddChar.map_add_eq_mul, sub_add_cancel, one_mul, hw]

variable [Module.Finite k V]

/-- For a nontrivial additive character `ψ` of a finite field `k` and a finite-dimensional
`k`-vector space `V`, every additive character of `V` is `ψ ∘ λ` for a unique linear form `λ`. -/
theorem bijective_compAddMonoidHom_dual (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    Bijective fun l : Module.Dual k V => ψ.compAddMonoidHom (l : V →+ k) := by
  have : Finite V := Module.finite_of_finite k
  have : Fintype V := Fintype.ofFinite V
  refine (injective_compAddMonoidHom_dual ψ hψ).bijective_of_nat_card_le ?_
  have hdual : Nat.card (Module.Dual k V) = Nat.card V :=
    (Nat.card_congr (Module.finBasis k V).toDualEquiv.toEquiv).symm
  rw [hdual, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- The same statement for linear forms over a ring `R` mapping onto `k`: if `V` is an
`R`-module whose `R`-action factors through `R → k`, every additive character of `V` is `ψ ∘ λ`
for a unique `R`-linear `λ : V → k`. -/
theorem bijective_compAddMonoidHom_linearMap {R : Type*} [CommRing R] [Algebra R k] [Module R V]
    [IsScalarTower R k V] (hs : Surjective (algebraMap R k)) (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) :
    Bijective fun l : V →ₗ[R] k => ψ.compAddMonoidHom (l : V →+ k) :=
  (bijective_compAddMonoidHom_dual ψ hψ).comp (LinearMap.extendScalarsOfSurjectiveEquiv hs).bijective

end Dual

/-- Composition with an additive isomorphism `κ : V ≃ W` is a bijection from the additive
characters of `W` to those of `V`. -/
theorem bijective_compAddMonoidHom_addEquiv {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (κ : V ≃+ W) : Bijective fun χ : AddChar W ℂ => χ.compAddMonoidHom κ.toAddMonoidHom := by
  refine Function.bijective_iff_has_inverse.2
    ⟨fun χ => χ.compAddMonoidHom κ.symm.toAddMonoidHom, fun χ => ?_, fun χ => ?_⟩
  · refine DFunLike.ext _ _ fun w => ?_
    simp
  · refine DFunLike.ext _ _ fun v => ?_
    simp

end Langlands.HarishChandraSchwartz

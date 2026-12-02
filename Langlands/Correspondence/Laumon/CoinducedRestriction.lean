import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction
import Langlands.Correspondence.Laumon.TorsionCompletionSwanAdditivity
import Langlands.Correspondence.Laumon.LadicSwanInduction
import Langlands.LocalFactor.Ramification.Herbrand.UnramifiedExtension

/-!
# Restriction of a coinduced module: Mackey's decomposition

Let `j : H →* G` be an injective group homomorphism, `N` an action of `H` on an abelian group and
`CoInd N = coinducedAction j N` the action of `G` by right translation on the functions
`F : G → N` with `F (j h * g) = h • F g`. Let `ψ : Γ →* G` be a group homomorphism and
`s : T → G` a family meeting every double coset `ψ(Γ) g j(H)` in exactly one index `t`. For each
`t`, let `ι_t : Γ_t →* Γ` and `κ_t : Γ_t →* H` satisfy `ψ (ι_t a) s_t = s_t j (κ_t a)`, and
suppose that every `γ ∈ Γ` with `s_t⁻¹ ψ(γ) s_t ∈ j(H)` lies in the image of `ι_t`; so `ι_t(Γ_t)`
is the preimage of `s_t j(H) s_t⁻¹` and `κ_t` is conjugation by `s_t⁻¹` on it.

The map `F ↦ (t ↦ (γ ↦ F (s_t⁻¹ ψ(γ))))` is a bijection from the functions in `CoInd N` to the
product over `t` of the functions in `CoInd_t = coinducedAction ι_t (N restricted along κ_t)`.
It intertwines the action through `ψ` with the componentwise action of `Γ`
(`CoinducedRestriction.restrictEquiv` and `CoinducedRestriction.restrictEquiv_ρ`). This is
the coinduced-function form of Mackey's formula (Serre, *Linear Representations of Finite
Groups*, §7.3, Proposition 22, printed p. 58), with `ψ : Γ →* G` arbitrary. The component
for `ψ(Γ) s_t j(H)` reads the functions on `j(H) s_t⁻¹ ψ(Γ)`.

Consequently the fixed points of any subgroup of `Γ` in `CoInd N` and in the product correspond
(`CoinducedRestriction.natCard_invariants`), and the cardinality Swan conductor (`cardinalSwan`)
of `CoInd N` along `ψ` is the sum of those of the modules `CoInd_t`
(`cardinalSwan_coinducedAction_eq_sum`) when `T` is finite, `Γ` is the absolute Galois group
of `κ((t))` for a finite field `κ`, and the modules `CoInd_t` are finite and discrete.

## Main results

* `CoinducedRestriction.restrictEquiv`: the bijection `CoInd N ≃ Π_t CoInd_t`;
  `CoinducedRestriction.restrictEquiv_ρ`: it carries the action of `ψ γ` to the action of `γ`.
* `CoinducedRestriction.natCard_invariants`: `|CoInd(N)^{ψ(S)}| = Π_t |CoInd_t^S|` for every
  subgroup `S` of `Γ`, and `CoinducedRestriction.natCard_eq_prod`: `|CoInd N| = Π_t |CoInd_t|`.
* `isDiscreteModule_coinducedAction_restrictScalarsHom`: the module coinduced along
  `Gal(Ω/E) ⊆ Gal(Ω/K)`, for `E / K` finite and `Ω / K` Galois, from a finite discrete module is
  discrete.
* `cardinalSwan_coinducedAction_eq_sum`: `sw(CoInd N) = Σ_t sw(CoInd_t)` for the cardinality
  Swan conductors along `ψ` and along the identity of the absolute Galois group of `κ((t))`.
-/

noncomputable section

universe u v w u₁ u₂ u₃

open CategoryTheory

namespace Langlands.Henniart.Laumon

namespace CoinducedRestriction

variable {G : Type u} {H : Type w} {Γ : Type u₁} [Group G] [Group H] [Group Γ]
  {T : Type u₃} {Γ' : T → Type u₂} [∀ t, Group (Γ' t)]
  (j : H →* G) (ψ : Γ →* G) (s : T → G) (ι : ∀ t, Γ' t →* Γ) (κ : ∀ t, Γ' t →* H)
  (N : Action AddCommGrpCat.{v} H)

/-- The `t`-th Mackey summand: the module coinduced along `ι t` from `N` restricted along
`κ t`. -/
abbrev summand (t : T) : Action AddCommGrpCat.{max u₁ v} Γ :=
  coinducedAction (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N)

/-- The action of a product on an action of a group on an abelian group, elementwise. -/
lemma ρ_mul_apply' {Λ : Type*} [Group Λ] (M : Action AddCommGrpCat.{v} Λ) (a b : Λ) (m : M.V) :
    (M.ρ (a * b)).asHom.hom m = (M.ρ a).asHom.hom ((M.ρ b).asHom.hom m) := by
  rw [map_mul]
  rfl

/-- The action of the identity is the identity, elementwise. -/
lemma ρ_one_apply' {Λ : Type*} [Group Λ] (M : Action AddCommGrpCat.{v} Λ) (m : M.V) :
    (M.ρ 1).asHom.hom m = m := by
  rw [map_one]
  rfl

variable {j ψ s ι κ}

section Map

variable (hconj : ∀ t (a : Γ' t), ψ (ι t a) * s t = s t * j (κ t a))
include hconj

lemma inv_mul_conj (t : T) (a : Γ' t) (γ : Γ) :
    (s t)⁻¹ * ψ (ι t a * γ) = j (κ t a) * ((s t)⁻¹ * ψ γ) := by
  have h := hconj t a
  rw [map_mul, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]

/-- The `t`-th component `γ ↦ F (s_t⁻¹ ψ(γ))` of a coinduced function `F`. -/
def restrictFun (F : coinducedSubgroup j N) (t : T) :
    coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N) :=
  ⟨fun γ ↦ F.1 ((s t)⁻¹ * ψ γ), fun a γ ↦ by
    change F.1 ((s t)⁻¹ * ψ (ι t a * γ)) = (N.ρ (κ t a)).asHom.hom (F.1 ((s t)⁻¹ * ψ γ))
    rw [inv_mul_conj hconj, F.2]⟩

@[simp]
lemma restrictFun_apply (F : coinducedSubgroup j N) (t : T) (γ : Γ) :
    (restrictFun N hconj F t).1 γ = F.1 ((s t)⁻¹ * ψ γ) :=
  rfl

/-- `restrictFun` carries the action of `ψ γ` to the action of `γ`. -/
lemma restrictFun_ρ (γ₀ : Γ) (F : coinducedSubgroup j N) (t : T) :
    restrictFun N hconj (((coinducedAction j N).ρ (ψ γ₀)).asHom.hom F) t =
      ((summand ι κ N t).ρ γ₀).asHom.hom (restrictFun N hconj F t) := by
  apply Subtype.ext
  funext γ
  change F.1 ((s t)⁻¹ * ψ γ * ψ γ₀) = F.1 ((s t)⁻¹ * ψ (γ * γ₀))
  rw [map_mul, mul_assoc]

end Map

section Bijection

variable (hj : Function.Injective j) (hconj : ∀ t (a : Γ' t), ψ (ι t a) * s t = s t * j (κ t a))
  (hrange : ∀ t (γ : Γ), (s t)⁻¹ * ψ γ * s t ∈ j.range → γ ∈ (ι t).range)
  (hdecomp : ∀ g : G, ∃! t : T, ∃ (γ : Γ) (h : H), g = ψ γ * s t * j h)

include hj hconj hrange in
/-- Two decompositions `ψ γ₁ s_t j h₁ = ψ γ₂ s_t j h₂` give the same value
`h⁻¹ • Φ_t (γ⁻¹)` for a family `Φ` of coinduced functions. -/
lemma value_eq (Φ : ∀ t, coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N))
    {t : T} {γ₁ γ₂ : Γ} {h₁ h₂ : H} (e : ψ γ₁ * s t * j h₁ = ψ γ₂ * s t * j h₂) :
    (N.ρ h₁⁻¹).asHom.hom ((Φ t).1 γ₁⁻¹) = (N.ρ h₂⁻¹).asHom.hom ((Φ t).1 γ₂⁻¹) := by
  have key : (s t)⁻¹ * ψ (γ₂⁻¹ * γ₁) * s t = j (h₂ * h₁⁻¹) := by
    have e' : ψ γ₁ * s t = ψ γ₂ * s t * j h₂ * (j h₁)⁻¹ := by
      rw [← e]
      group
    rw [map_mul, map_inv, map_mul, map_inv]
    calc (s t)⁻¹ * ((ψ γ₂)⁻¹ * ψ γ₁) * s t = (s t)⁻¹ * (ψ γ₂)⁻¹ * (ψ γ₁ * s t) := by group
      _ = j h₂ * (j h₁)⁻¹ := by rw [e']; group
  obtain ⟨a, ha⟩ := hrange t _ ⟨_, key.symm⟩
  have hκ : κ t a = h₂ * h₁⁻¹ := by
    apply hj
    rw [← key, ← ha]
    have := hconj t a
    rw [eq_comm, mul_assoc, this, inv_mul_cancel_left]
  have hγ : γ₁⁻¹ = ι t a⁻¹ * γ₂⁻¹ := by
    rw [map_inv, ha]
    group
  have hΦ := (Φ t).2 a⁻¹ γ₂⁻¹
  change (Φ t).1 (ι t a⁻¹ * γ₂⁻¹) = (N.ρ (κ t a⁻¹)).asHom.hom ((Φ t).1 γ₂⁻¹) at hΦ
  have hh : h₁⁻¹ * κ t a⁻¹ = h₂⁻¹ := by
    rw [map_inv, hκ]
    group
  calc (N.ρ h₁⁻¹).asHom.hom ((Φ t).1 γ₁⁻¹)
      = (N.ρ h₁⁻¹).asHom.hom ((N.ρ (κ t a⁻¹)).asHom.hom ((Φ t).1 γ₂⁻¹ : N.V)) := by
        rw [hγ]
        exact congrArg _ hΦ
    _ = (N.ρ (h₁⁻¹ * κ t a⁻¹)).asHom.hom ((Φ t).1 γ₂⁻¹ : N.V) := (ρ_mul_apply' N _ _ _).symm
    _ = (N.ρ h₂⁻¹).asHom.hom ((Φ t).1 γ₂⁻¹ : N.V) :=
        congrArg (fun h : H ↦ (N.ρ h).asHom.hom ((Φ t).1 γ₂⁻¹ : N.V)) hh

/-- The index `t` of a chosen decomposition `g = ψ γ s_t j h`. -/
def decompT (g : G) : T := (hdecomp g).exists.choose

/-- The element `γ` of a chosen decomposition `g = ψ γ s_t j h`. -/
def decompΓ (g : G) : Γ := (hdecomp g).exists.choose_spec.choose

/-- The element `h` of a chosen decomposition `g = ψ γ s_t j h`. -/
def decompH (g : G) : H := (hdecomp g).exists.choose_spec.choose_spec.choose

lemma decomp_spec (g : G) :
    g = ψ (decompΓ hdecomp g) * s (decompT hdecomp g) * j (decompH hdecomp g) :=
  (hdecomp g).exists.choose_spec.choose_spec.choose_spec

/-- The coinduced function with prescribed components: `g ↦ h⁻¹ • Φ_t (γ⁻¹)` for the chosen
decomposition `g⁻¹ = ψ γ s_t j h`. -/
def extendFun (Φ : ∀ t, coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N))
    (g : G) : N.V :=
  (N.ρ (decompH hdecomp g⁻¹)⁻¹).asHom.hom ((Φ (decompT hdecomp g⁻¹)).1 (decompΓ hdecomp g⁻¹)⁻¹)

include hj hconj hrange in
/-- `extendFun` may be computed with any decomposition of `g⁻¹`. -/
lemma extendFun_eq (Φ : ∀ t, coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N))
    {g : G} {t : T} {γ : Γ} {h : H} (e : g⁻¹ = ψ γ * s t * j h) :
    extendFun N hdecomp Φ g = (N.ρ h⁻¹).asHom.hom ((Φ t).1 γ⁻¹) := by
  have ht : t = decompT hdecomp g⁻¹ :=
    (hdecomp g⁻¹).unique ⟨γ, h, e⟩ ⟨_, _, decomp_spec hdecomp g⁻¹⟩
  subst ht
  exact value_eq N hj hconj hrange Φ ((decomp_spec hdecomp g⁻¹).symm.trans e)

include hj hconj hrange in
/-- `extendFun` satisfies the coinduction condition. -/
lemma extendFun_mem
    (Φ : ∀ t, coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N)) :
    extendFun N hdecomp Φ ∈ coinducedSubgroup j N := by
  intro h₀ g
  have e := decomp_spec hdecomp g⁻¹
  have e' : (j h₀ * g)⁻¹ = ψ (decompΓ hdecomp g⁻¹) * s (decompT hdecomp g⁻¹) *
      j (decompH hdecomp g⁻¹ * h₀⁻¹) := by
    conv_lhs => rw [mul_inv_rev, e]
    rw [map_mul, map_inv]
    group
  rw [extendFun_eq N hj hconj hrange hdecomp Φ e', extendFun]
  have hh : (decompH hdecomp g⁻¹ * h₀⁻¹)⁻¹ = h₀ * (decompH hdecomp g⁻¹)⁻¹ := by group
  calc (N.ρ (decompH hdecomp g⁻¹ * h₀⁻¹)⁻¹).asHom.hom
        ((Φ (decompT hdecomp g⁻¹)).1 (decompΓ hdecomp g⁻¹)⁻¹ : N.V)
      = (N.ρ (h₀ * (decompH hdecomp g⁻¹)⁻¹)).asHom.hom
          ((Φ (decompT hdecomp g⁻¹)).1 (decompΓ hdecomp g⁻¹)⁻¹ : N.V) :=
        congrArg (fun h : H ↦ (N.ρ h).asHom.hom
          ((Φ (decompT hdecomp g⁻¹)).1 (decompΓ hdecomp g⁻¹)⁻¹ : N.V)) hh
    _ = _ := ρ_mul_apply' N _ _ _

include hj hconj hrange in
lemma restrictFun_extendFun
    (Φ : ∀ t, coinducedSubgroup (ι t) ((Action.res AddCommGrpCat.{v} (κ t)).obj N)) :
    restrictFun N hconj ⟨extendFun N hdecomp Φ, extendFun_mem N hj hconj hrange hdecomp Φ⟩ = Φ := by
  funext t
  apply Subtype.ext
  funext γ
  change extendFun N hdecomp Φ ((s t)⁻¹ * ψ γ) = (Φ t).1 γ
  have e : ((s t)⁻¹ * ψ γ)⁻¹ = ψ γ⁻¹ * s t * j 1 := by
    rw [map_one, map_inv]
    group
  rw [extendFun_eq N hj hconj hrange hdecomp Φ e, inv_one, inv_inv]
  exact ρ_one_apply' N ((Φ t).1 γ : N.V)

include hdecomp in
lemma restrictFun_injective : Function.Injective (restrictFun N hconj) := by
  intro F F' hFF'
  apply Subtype.ext
  funext g
  obtain ⟨t, γ, h, e⟩ := (hdecomp g⁻¹).exists
  have hg : g = j h⁻¹ * ((s t)⁻¹ * ψ γ⁻¹) := by
    rw [← inv_inv g, e, map_inv, map_inv]
    group
  have h1 := congrArg (fun Φ ↦ (Φ t).1 γ⁻¹) hFF'
  simp only [restrictFun_apply] at h1
  rw [hg, F.2, F'.2, h1]

/-- **Mackey's decomposition.** The bijection `CoInd N ≃ Π_t CoInd_t`,
`F ↦ (t ↦ (γ ↦ F (s_t⁻¹ ψ(γ))))`. -/
def restrictEquiv : (coinducedAction j N).V ≃ ∀ t, (summand ι κ N t).V :=
  Equiv.ofBijective (restrictFun N hconj)
    ⟨restrictFun_injective N hconj hdecomp, fun Φ ↦
      ⟨⟨extendFun N hdecomp Φ, extendFun_mem N hj hconj hrange hdecomp Φ⟩,
        restrictFun_extendFun N hj hconj hrange hdecomp Φ⟩⟩

/-- `restrictEquiv` carries the action of `ψ γ` to the action of `γ` on each component. -/
lemma restrictEquiv_ρ (γ₀ : Γ) (F : (coinducedAction j N).V) (t : T) :
    restrictEquiv N hj hconj hrange hdecomp (((coinducedAction j N).ρ (ψ γ₀)).asHom.hom F) t =
      ((summand ι κ N t).ρ γ₀).asHom.hom (restrictEquiv N hj hconj hrange hdecomp F t) :=
  restrictFun_ρ N hconj γ₀ F t

include hj hconj hrange hdecomp in
/-- **Fixed points under Mackey's decomposition.** For finite `T` and every subgroup `S` of `Γ`,
the functions in `CoInd N` fixed by `ψ(S)` are counted by the product of the cardinalities
of the `S`-fixed functions in `CoInd_t`. -/
theorem natCard_invariants [Fintype T] (S : Subgroup Γ) :
    Nat.card {F : (coinducedAction j N).V //
        ∀ g ∈ S, ((coinducedAction j N).ρ (ψ g)).asHom.hom F = F} =
      ∏ t, Nat.card {F : (summand ι κ N t).V //
        ∀ g ∈ S, ((summand ι κ N t).ρ g).asHom.hom F = F} := by
  let e := restrictEquiv N hj hconj hrange hdecomp
  have hiff : ∀ F : (coinducedAction j N).V,
      (∀ g ∈ S, ((coinducedAction j N).ρ (ψ g)).asHom.hom F = F) ↔
        ∀ t, ∀ g ∈ S, ((summand ι κ N t).ρ g).asHom.hom (e F t) = e F t := by
    intro F
    constructor
    · intro hF t g hg
      rw [← restrictEquiv_ρ, hF g hg]
    · intro hF g hg
      apply e.injective
      funext t
      rw [restrictEquiv_ρ, hF t g hg]
  let e₁ := Equiv.subtypeEquiv (q := fun Φ : (∀ t, (summand ι κ N t).V) ↦
    ∀ t, ∀ g ∈ S, ((summand ι κ N t).ρ g).asHom.hom (Φ t) = Φ t) e hiff
  let e₂ := Equiv.subtypePiEquivPi (p := fun t (x : (summand ι κ N t).V) ↦
    ∀ g ∈ S, ((summand ι κ N t).ρ g).asHom.hom x = x)
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_pi]

include hj hconj hrange hdecomp in
/-- `|CoInd N| = Π_t |CoInd_t|`. -/
theorem natCard_eq_prod [Fintype T] :
    Nat.card (coinducedAction j N).V = ∏ t, Nat.card (summand ι κ N t).V := by
  rw [Nat.card_congr (restrictEquiv N hj hconj hrange hdecomp), Nat.card_pi]

end Bijection

end CoinducedRestriction

section Discrete

open CoinducedRestriction

variable (K : Type*) {Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]

/-- The module coinduced along `Gal(Ω/E) ⊆ Gal(Ω/K)`, for `E / K` finite and `Ω / K` Galois,
from a finite discrete module `N` of `Gal(Ω/E)` is discrete: `N` is fixed by `Gal(Ω/L)` for a
finite Galois extension `L` of `E`, and the stabilizers of the coinduced functions contain the
open subgroup `Gal(Ω/M)` for a finite Galois extension `M ⊇ L` of `K`. -/
theorem isDiscreteModule_coinducedAction_restrictScalarsHom
    (N : Action AddCommGrpCat.{v} (Ω ≃ₐ[E] Ω)) [Finite N.V] (hN : Action.IsDiscreteModule N) :
    Action.IsDiscreteModule
      (coinducedAction (AlgEquiv.restrictScalarsHom K : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω)) N) := by
  obtain ⟨L, hL⟩ := exists_fixingSubgroup_forall_ρ_eq N hN (MonoidHom.id (Ω ≃ₐ[E] Ω))
    continuous_id
  obtain ⟨M, h, -, hLM⟩ :=
    Langlands.Ramification.Local.exists_finiteGalois_ge (⊥ : FiniteGaloisIntermediateField K Ω) L
  intro F
  refine Subgroup.isOpen_mono (H₁ := M.toIntermediateField.fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen M.toIntermediateField)
  intro σ hσ
  rw [Action.mem_stabilizer]
  apply Subtype.ext
  funext γ
  change (F : coinducedSubgroup _ N).1 (γ * σ) = (F : coinducedSubgroup _ N).1 γ
  -- `γ σ γ⁻¹` fixes `M ⊇ E`, so it comes from `Gal(Ω/E)` and fixes `L`.
  have hc : γ * σ * γ⁻¹ ∈ M.toIntermediateField.fixingSubgroup :=
    (inferInstance : M.toIntermediateField.fixingSubgroup.Normal).conj_mem σ hσ γ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hc
  have hcE : γ * σ * γ⁻¹ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact hc x (h ⟨x, hx⟩)
  rw [← range_restrictScalarsHom_intermediateField] at hcE
  obtain ⟨a, ha⟩ := hcE
  have haL : a ∈ L.toIntermediateField.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have := hc x (hLM hx)
    rw [← ha] at this
    exact this
  have e : γ * σ = AlgEquiv.restrictScalarsHom K a * γ := by
    rw [ha]
    group
  rw [e, (F : coinducedSubgroup _ N).2]
  exact hL a haL _

end Discrete

section Swan

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

open CoinducedRestriction MeasureTheory

/-- **The cardinality Swan conductor under Mackey's decomposition.** In the setting of
`CoinducedRestriction.restrictEquiv`, with `Γ` the absolute Galois group of `κ((t))` and finite
discrete modules `CoInd_t`, the cardinality Swan conductor of `CoInd N` along `ψ` is the sum of
those of the `CoInd_t` along the identity. -/
theorem cardinalSwan_coinducedAction_eq_sum {G : Type u} {H : Type w} [Group G] [Group H]
    {T : Type u₃} [Fintype T] (κ₀ : Type u₁) [Field κ₀] [Finite κ₀]
    {Γ' : T → Type u₂} [∀ t, Group (Γ' t)] {j : H →* G}
    {ψ : Gal(SeparableClosure (LaurentSeries κ₀)/LaurentSeries κ₀) →* G} {s : T → G}
    {ι : ∀ t, Γ' t →* Gal(SeparableClosure (LaurentSeries κ₀)/LaurentSeries κ₀)}
    {κ : ∀ t, Γ' t →* H} (N : Action AddCommGrpCat.{v} H) (hj : Function.Injective j)
    (hconj : ∀ t (a : Γ' t), ψ (ι t a) * s t = s t * j (κ t a))
    (hrange : ∀ t γ, (s t)⁻¹ * ψ γ * s t ∈ j.range → γ ∈ (ι t).range)
    (hdecomp : ∀ g : G, ∃! t : T, ∃ γ h, g = ψ γ * s t * j h)
    (hfin : ∀ t, Finite (summand ι κ N t).V)
    (hdisc : ∀ t, Action.IsDiscreteModule (summand ι κ N t)) :
    cardinalSwan (coinducedAction j N) κ₀ ψ =
      ∑ t, cardinalSwan (summand ι κ N t) κ₀ (MonoidHom.id _) := by
  have hint : ∀ t, IntegrableOn (fun v : ℝ ↦ Real.log ((Nat.card (summand ι κ N t).V : ℝ) /
      Nat.card {m : (summand ι κ N t).V // ∀ g ∈
        Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup (LaurentSeries κ₀)
          (SeparableClosure (LaurentSeries κ₀)) v,
        ((summand ι κ N t).ρ (MonoidHom.id _ g)).asHom.hom m = m})) (Set.Ioi 0) := by
    intro t
    have := hfin t
    refine (integrableOn_swanIntegrand (summand ι κ N t) (MonoidHom.id _) (hdisc t) continuous_id
      (b := Real.exp 1) (by simp)).congr_fun
      (fun v _ ↦ ?_) measurableSet_Ioi
    simp [swanIntegrand, Real.logb, Real.log_exp]
  unfold cardinalSwan
  rw [← integral_finsetSum _ (fun t _ ↦ hint t)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ ?_)
  simp only [MonoidHom.id_apply]
  rw [natCard_invariants N hj hconj hrange hdecomp, natCard_eq_prod N hj hconj hrange hdecomp]
  push_cast
  rw [← Finset.prod_div_distrib, Real.log_prod]
  intro t _
  have := hfin t
  have h1 : 0 < Nat.card (summand ι κ N t).V := Nat.card_pos_iff.2 ⟨⟨0⟩, inferInstance⟩
  have h2 : 0 < Nat.card {m : (summand ι κ N t).V // ∀ g ∈
      Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup (LaurentSeries κ₀)
        (SeparableClosure (LaurentSeries κ₀)) v,
      ((summand ι κ N t).ρ (MonoidHom.id _ g)).asHom.hom m = m} :=
    Nat.card_pos_iff.2 ⟨⟨⟨0, fun _ _ ↦ map_zero _⟩⟩, inferInstance⟩
  exact div_ne_zero (by exact_mod_cast h1.ne') (by exact_mod_cast h2.ne')

end Swan


end Langlands.Henniart.Laumon

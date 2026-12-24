import Langlands.Endoscopy.Weighted.UnramifiedLaurent
import Langlands.Endoscopy.Weighted.DiagonalTwist

/-! # Local deck maps at the marked fibres of a diagonal twist -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalTwist

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {D : Type u} [Field D] [ValuativeRel D] [TopologicalSpace D]
    [IsNonarchimedeanLocalField D] {Γ : Type*} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient D Γ} {k K : Type u} [Field k] [Finite k] [Field K]
    [Algebra k K] [Finite K] [Algebra k (SeparableClosure D)]
    {n : ℕ} [NeZero n] (T : DiagonalTwist π k K n) (s : Bool)

local notation "Ω" => SeparableClosure D

/-- Evaluation in the local separable closure via the chosen marked branch. -/
def localChart : T.P.rationalPatch s →ₐ[k] Ω :=
  T.E.embed.comp (T.P.markedPoint s).series

theorem localChart_injective : Function.Injective (T.localChart s) :=
  T.E.injective.comp (T.P.markedPoint s).series_injective

theorem fr_localChart (x : T.P.rationalPatch s) :
    T.E.fr (T.localChart s x) =
      T.localChart s (T.P.rationalDeck s (T.P.multiplier s) x) := by
  rw [localChart, AlgHom.comp_apply, T.E.frobenius, T.P.arithmetic_series]
  rfl

theorem pow_fr_localChart (m : ℕ) (x : T.P.rationalPatch s) :
    (T.E.fr ^ m) (T.localChart s x) =
      T.localChart s (T.P.rationalDeck s (T.P.multiplier s ^ m) x) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, map_one]; rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', map_mul, AlgEquiv.mul_apply, ih, T.fr_localChart,
      AlgEquiv.mul_apply]

private def deckAt (τ : Gal(Ω/D)) : rootsOfUnity n K :=
  T.P.multiplier s ^ (T.E.powers τ).choose

private theorem deckAt_spec (τ : Gal(Ω/D)) (x : T.P.rationalPatch s) :
    τ (T.localChart s x) = T.localChart s (T.P.rationalDeck s (T.deckAt s τ) x) :=
  ((T.E.powers τ).choose_spec.2 ((T.P.markedPoint s).series x)).trans
    (T.pow_fr_localChart s _ x)

/-- The action of the local absolute Galois group on the marked branch,
expressed in the deck group of the pencil. -/
def localDeck : Gal(Ω/D) →* rootsOfUnity n K where
  toFun := T.deckAt s
  map_one' := by
    apply T.P.rationalDeck_free s (T.localChart s).toRingHom
    intro x
    change T.localChart s _ = T.localChart s _
    rw [← T.deckAt_spec, map_one]
    rfl
  map_mul' σ τ := by
    apply T.P.rationalDeck_free s (T.localChart s).toRingHom
    intro x
    change T.localChart s _ = T.localChart s _
    rw [← T.deckAt_spec, AlgEquiv.mul_apply, T.deckAt_spec, T.deckAt_spec, map_mul,
      AlgEquiv.mul_apply]

theorem localDeck_spec (τ : Gal(Ω/D)) (x : T.P.rationalPatch s) :
    τ (T.localChart s x) = T.localChart s (T.P.rationalDeck s (T.localDeck s τ) x) :=
  T.deckAt_spec s τ x

theorem localDeck_fr : T.localDeck s T.E.fr = T.P.multiplier s := by
  apply T.P.rationalDeck_free s (T.localChart s).toRingHom
  intro x
  exact (T.localDeck_spec s T.E.fr x).symm.trans (T.fr_localChart s x)

theorem localDeck_split (τ : Gal(Ω/D)) : T.localDeck false τ = 1 := by
  change (1 : rootsOfUnity n K) ^ (T.E.powers τ).choose = 1
  exact one_pow _

theorem localDeck_twisted (τ : Gal(Ω/D)) : T.d (T.localDeck true τ) = π.proj τ := by
  change T.d (T.P.multiplier true ^ (T.E.powers τ).choose) = _
  rw [map_pow, T.twisted]
  exact (T.E.powers τ).choose_spec.1.symm

theorem comp_localDeck : T.d.comp (T.localDeck s) = if s then π.proj else 1 := by
  cases s
  · ext τ
    rw [MonoidHom.comp_apply, T.localDeck_split, map_one]
    rfl
  · exact MonoidHom.ext T.localDeck_twisted

end Langlands.Endoscopy.Weighted.DiagonalTwist

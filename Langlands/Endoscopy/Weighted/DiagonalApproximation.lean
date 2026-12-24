import Langlands.Endoscopy.Weighted.DiagonalRegularSections
import Langlands.Endoscopy.Weighted.UnramifiedSeries

/-! # Approximation of integral local parameters at the twisted branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Nonstandard Ngo InvariantCoordinates LocalField Filter

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} [Algebra k F] [Algebra k (SeparableClosure F)]
    [IsScalarTower k F (SeparableClosure F)] (E : UnramifiedSeries π k K)
    {d : rootsOfUnity n K →* Γ}
    {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {R : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S R}
    [Module.Free ℤ U] [Module.Finite ℤ U]
    {δ : Γ →* R.Aut} {ρ : Γ →* D.datum.Aut}

local notation "I" => Fin (Module.finrank ℤ U)
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- Evaluate the generator sections in the local field at the twisted branch. -/
def localPoint (T : ToralGenerators k R) (x : Fin (Module.finrank ℤ U) → P.Pair) :
    toralInvariants k R →ₐ[k] Ω :=
  point T (fun i => E.embed ((P.markedPoint true).series (x i).1))

variable {P E} {T : ToralGenerators k R}

omit [Algebra k F] [IsScalarTower k F (SeparableClosure F)] in
theorem linear_of_multiplier (hd : d (P.multiplier true) = π.proj E.fr)
    (h : LinearAction T (δ.comp d)) : LinearAction T δ := by
  intro g i
  obtain ⟨τ, rfl⟩ := π.surj g
  obtain ⟨m, hm, _⟩ := E.powers τ
  rw [hm, ← hd, ← map_pow]
  exact h _ i

theorem rational_localPoint (hd : d (P.multiplier true) = π.proj E.fr)
    (h : LinearAction T (δ.comp d)) {x : I → P.Pair}
    (hx : Compatible T (δ.comp d) P.onPair x) :
    RationalQuotient π δ (P.localPoint E T x) := by
  apply (E.rational_iff_coeff (linear_of_multiplier hd h) _).mpr
  intro m i
  rw [← hd, ← FibrePoint.atOrder_apply, frobenius_atOrder]
  have he := congrArg Prod.fst (hx (P.multiplier true) i)
  rw [onPair_apply, Prod.fst_sum] at he
  dsimp only [Prod.smul_fst] at he
  rw [he, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- A single truncated expansion works for every section tuple having these jets. -/
theorem exists_approximating_jet (hd : d (P.multiplier true) = π.proj E.fr)
    (h : LinearAction T (δ.comp d)) {a : toralInvariants k R →ₐ[k] Ω}
    (ha : RationalQuotient π δ a) (hi : ∀ f, 0 ≤ ν (a f)) (N : ℕ) :
    ∃ v : Fin N → I → K, TwistedJet T (δ.comp d) (P.multiplier true) v ∧
      ∀ x : I → P.Pair, (∀ (j : Fin N) i, (P.markedPoint true).atOrder j.val (x i).1 = v j i) →
        SameGeneratorJet T ν N a (P.localPoint E T x) := by
  obtain ⟨y, hy, he⟩ := E.exists_series (linear_of_multiplier hd h) ha hi
  refine ⟨fun j i => PowerSeries.coeff j.val (y i), ?_, ?_⟩
  · intro j i
    have hj := he j.val i
    rw [← hd] at hj
    exact hj
  · intro x hx i
    rw [localPoint, point_generator, ← hy]
    exact E.valuation_of_coeff_eq fun j => (hx j i).symm

variable {L : Type*} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [Finite L] (A : RegularData (k := k) C (δ.comp d) L)

/-- Simultaneous marked-fibre interpolation and approximation in the invariant
quotient for every integral regular parameter. -/
theorem RegularData.eventually_approximate (hd : d (P.multiplier true) = π.proj E.fr)
    (hC : C.MatchesAction ρ δ) (hn : 1 < n) (hk : 2 < Module.finrank k K)
    (hq : n * Nat.card D.I < Nat.card k) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ b : RegularParameter π ρ S, b.Integral →
      ∀ X : ToralPoint D Ω, toralOrbit S X = b.val →
      ∃ v : Fin (N+1) → I → K, ∃ x : I → P.Pair,
        P.OpenSections A.T (δ.comp d) m (C.ambientDiscriminant A.T) v A.splitValues A.auxValues x ∧
        RationalQuotient π δ (P.localPoint E A.T x) ∧
        SameGeneratorJet A.T ν (N+1) (C.point k X) (P.localPoint E A.T x) := by
  have hc : C.MatchesAction (ρ.comp d) (δ.comp d) := fun ξ => hC (d ξ)
  filter_upwards [A.eventually_regularSections P N hc hn hk hq] with m hm b hb X hx
  have ha : RationalQuotient π δ (C.point k X) :=
    LeviQuotientChart.rational_of_parameter hC hx
  obtain ⟨v, hv, he⟩ := exists_approximating_jet hd A.linear ha
    (C.integral k ((b.integral_iff hx).mp hb)) (N+1)
  obtain ⟨x, hs⟩ := hm v hv
  exact ⟨v, x, hs, rational_localPoint hd A.linear hs.compatible, he x hs.twisted⟩

end Langlands.Endoscopy.Weighted.DiagonalPencil

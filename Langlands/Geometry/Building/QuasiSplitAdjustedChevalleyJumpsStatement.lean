import Langlands.Geometry.Building.QuasiSplitChevalleyApartment
import Langlands.Geometry.Building.ChevalleyValueLattices
import Langlands.Geometry.Building.AffineRootSystem
import Langlands.GroupScheme.Rational.RootGaloisOrbits
import Langlands.FieldTheory.HenselianSeparableIntegerAddValuation

/-! # Jump sets at the adjusted Chevalley point and special points of a quasi-split apartment -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.FieldTheory

namespace Langlands.Geometry.Building

open Classical in
/-- KP Construction 6.1.18, Fact 6.5.1 and Proposition 6.4.11 for a quasi-split group.
Let `P` be a Galois-compatible pinning over a finite Galois extension `K/k` whose torus is a
closed subgroup representing the centralizer of the maximal split torus `B.S`, and let `o` be
its unadjusted Chevalley point. For an absolute root `β` of the torus of `P` over `K`, `v_β` is
the positive generator of the value group of its root field. For lifts `β` of a multipliable
relative root `a` and `γ` of `2a` with `γ - β` a root, `μ(β, γ)` is the number of KP (2.8.1)
for the quadratic extension of root fields: the supremum of `ω(x)` over `x` in the root field
of `β` with `x + x̄ = 1`, where `x̄` is the action of any Galois element fixing the root field of
`γ` but not that of `β`, and `ω` is the prolongation of the valuation of `k`.

An adjustment vector `w` has `a(w) = 0` on each simple relative root `a` with `2a` not a root and
`a(w) = μ/2` on each simple relative root `a` with `2a` a root; such vectors exist. The
adjusted Chevalley point is `o' = o - w`. For every nondivisible relative root `a` with a lift
`β`, an affine functional with derivative `a` is an extended affine root exactly when its value
at `o'` lies in `J_a`, which is `v_β ℤ` if `2a` is not a root and `(v_β / 2) ℤ` if it is, and
it is an affine root exactly when its value at `o'` lies in `v_β ℤ`. If `2a` is a root and `γ`
lifts `2a`, an affine functional with derivative `2a` is an affine root exactly when its value
at `o'` lies in `v_β ℤ`, when `v_γ = v_β`, and in `v_β (2ℤ + 1)` otherwise. Finally, for `x₀`
either `o` or `o'`, the point `x₀ + w'` is special exactly when `a(w') ∈ J_a` for all
nondivisible relative roots `a`, and exactly when this holds for the simple relative roots. -/
def QuasiSplitAdjustedChevalleyJumpsStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring) (B : IntegerValuationBuildingData v G)
    (P : GaloisCompatiblePinningData k K G)
    (hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion)
    (hjc : IsClosedSubgroup P.inclusion),
    let o := B.chevalleyPoint hv hH P hj hjc
    let Φ := roots (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus)
      (G := (GroupScheme.baseChange (algebraBaseMap k K)).obj G)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map P.inclusion)
    -- `β` is a lift of the relative root `a`
    let IsLift : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus) →
        characterLattice B.S → Prop := fun β a =>
      (CommGroupScheme.baseChange (algebraBaseMap k K)).map
          (Additive.ofMul (torusCentralizerFactor B.i hj) : B.S ⟶ P.torus) ≫ β =
        characterLattice.baseChange (algebraBaseMap k K) B.S a
    -- the simple roots of `P`, as characters of the torus over `K`
    let simple : P.pinning.base.support →
        characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj P.torus) :=
      fun t => characterLattice.congr P.torusIso (P.pinning.rootDatum.root t)
    let step : Φ → ℝ := fun β => henselianValueStep hv hH (rootOrbitField k K P.inclusion β)
    -- the number `μ` of KP (2.8.1) for the root fields of `γ ⊆` that of `β`
    let μ : Φ → Φ → ℝ := fun β γ =>
      sSup {t : ℝ | ∃ x : K, x ∈ rootOrbitField k K P.inclusion β ∧
        (∀ σ : K ≃ₐ[k] K, σ ∈ (rootOrbitField k K P.inclusion γ).fixingSubgroup →
          σ ∉ (rootOrbitField k K P.inclusion β).fixingSubgroup → x + σ x = 1) ∧
        henselianSeparableAddValuation v hH K x = (t : WithTop ℝ)}
    -- the adjustment vectors of Construction 6.1.18
    let IsAdjustment : V B.S → Prop := fun w =>
      ∀ (t : P.pinning.base.support) (a : characterLattice B.S), IsLift (simple t) a →
        (2 • a ∉ relativeRoots B.i → eval B.S a w = 0) ∧
        ∀ β γ : Φ, IsLift β a → IsLift γ (2 • a) → γ.val - β.val ∈ Φ →
          eval B.S a w = μ β γ / 2
    -- the generator of the jump set `J_a`
    let J : characterLattice B.S → Φ → ℝ := fun a β =>
      if 2 • a ∈ relativeRoots B.i then step β / 2 else step β
    (∃ w : V B.S, IsAdjustment w) ∧
    ∀ w : V B.S, IsAdjustment w →
      let o' := (rootAnnihilator B.i).mkQ (-w) +ᵥ o
      (∀ (a : relativeRoots B.i) (β : Φ), IsLift β a →
        (∀ c ∈ relativeRoots B.i, 2 • c ≠ a.val) →
        (∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i a →
          (ψ ∈ B.apartment.extendedAffineRoots ↔ ∃ n : ℤ, ψ o' = n * J a β) ∧
          (ψ ∈ B.affineRoots ↔ ∃ n : ℤ, ψ o' = n * step β)) ∧
        ∀ (h2 : 2 • a.val ∈ relativeRoots B.i) (γ : Φ), IsLift γ (2 • a.val) →
          ∀ ψ : B.Apartment →ᵃ[ℝ] ℝ, ψ.linear = rootForm B.i ⟨2 • a.val, h2⟩ →
            (ψ ∈ B.affineRoots ↔
              if step γ = step β then ∃ n : ℤ, ψ o' = n * step β
              else ∃ n : ℤ, ψ o' = (2 * n + 1) * step β)) ∧
      ∀ x₀ ∈ ({o, o'} : Set B.Apartment), ∀ w' : V B.S,
        (AffineRootSystem.IsSpecialPoint B.affineRoots ((rootAnnihilator B.i).mkQ w' +ᵥ x₀) ↔
          ∀ a ∈ relativeRoots B.i, (∀ c ∈ relativeRoots B.i, 2 • c ≠ a) →
            ∀ β : Φ, IsLift β a → ∃ n : ℤ, eval B.S a w' = n * J a β) ∧
        (AffineRootSystem.IsSpecialPoint B.affineRoots ((rootAnnihilator B.i).mkQ w' +ᵥ x₀) ↔
          ∀ (t : P.pinning.base.support) (a : characterLattice B.S), IsLift (simple t) a →
            ∀ β : Φ, IsLift β a → ∃ n : ℤ, eval B.S a w' = n * J a β)

end Langlands.Geometry.Building

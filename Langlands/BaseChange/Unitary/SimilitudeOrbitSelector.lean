import Langlands.BaseChange.Unitary.SimilitudeFiniteOrbitAvoidance
import Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoff

/-! # Finite local orbit lists from a compact adelic bound -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
open Langlands.QuotientIntegration
set_option maxRecDepth 2400
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField Opposite Topology
open _root_.Algebra
open Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.BaseChange.Unitary

section Selector

variable {H X : Type} [Group H] [Group X] (Γ : Subgroup H) (θ : H →* H) (ψ : X →* X)
  (p : H →* X) (K : Set H)

/-- A list of local points covering the projections of all rational orbits
that meet a given bound, up to local twisted conjugacy. -/
def SimilitudeOrbitSelector (T : Set X) : Prop :=
  ∀ q : Γ, ∀ h : H, twistedConj θ h q.val ∈ K →
    ∃ x ∈ T, IsTwistedConjugate ⊤ ψ x (p q.val)

variable [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]

theorem exists_similitudeOrbitSelector (hθ : Continuous θ) (hr : ∀ q ∈ Γ, θ q ∈ Γ)
    (hp : Function.Semiconj p θ ψ) (hk : IsCompact K) :
    ∃ T : Set X, T.Finite ∧ SimilitudeOrbitSelector Γ θ ψ p K T := by
  classical
  let f : H → ℂ := K.indicator 1
  have hf : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro x hx
    exact Set.mem_of_indicator_ne_zero hx
  obtain ⟨r⟩ := nonempty_contributingTwistedClasses Γ θ hθ hr f hf
  refine ⟨Set.range (fun i => p (r.representative i)), Set.finite_range _, ?_⟩
  intro q h hm
  obtain ⟨j, c, _, he⟩ := r.covers q ⟨h, by unfold f; rw [Set.indicator_of_mem hm]; exact one_ne_zero⟩
  refine ⟨_, ⟨j, rfl⟩, p c, trivial, ?_⟩
  rw [← he, map_mul, map_mul, map_inv, hp c]

end Selector

open private atFinite_ne_zero_of_average_ne_zero from
  Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoff

section Adelic

variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "A" => AdelicGroupPoints k G
local notation "A₁" => normOneSubgroup k G
local notation "Γ" => rationalNormOneSubgroup k G

variable (v : Langlands.Global.FinitePlace k)
local notation "X" => PlaceGroupPoints k G (.inr v)
local notation "p" => (atPlace k G (.inr v)).toMonoidHom.comp (normOneSubgroup k G).subtype

/-- For every test inside a fixed compact adelic bound, avoiding the selected
local orbits forces every contributing rational point to satisfy the local
fibre condition, provided that condition is invariant under twisted conjugacy. -/
theorem exists_similitudeFiniteOrbitList (d : SimilitudeTraceNormalization k G i)
    (θ : A₁ ≃ₜ* A₁) (ψ : X →* X) (hr : ∀ q ∈ Γ, θ q ∈ Γ)
    (hp : Function.Semiconj p θ ψ) {K : Set A} (hk : IsCompact K) :
    ∃ R : Set X, R.Finite ∧ ∀ (S : Finset (Langlands.Global.FinitePlace k))
      (U : SimilitudeTensorLevel k G S) (f : SimilitudeTensorTest k G U),
      v ∈ S → tsupport f.global ⊆ K → ∀ Q : X → Prop,
      (∀ x y, Q x → IsTwistedConjugate ⊤ ψ x y → Q y) →
      SimilitudeFiniteOrbitAvoidance ψ R Q (f.atFinite v) →
      ∀ q : Γ, (∃ h : A₁, similitudeCentralAverage k G i d f.global
        (twistedConj θ.toMonoidHom h q.val) ≠ 0) → Q (p q.val) := by
  let := d.finiteIndex
  let : CompactSpace (PositiveRationalQuotient k G T i) := d.compact
  let e := splitTorus.gmIso (Spec (CommRingCat.of k))
  let : CompactSpace (LeftQuotient Γ) :=
    (positiveQuotientHomeomorph k G T i d.injective PUnit e d.central).symm.compactSpace
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp
    (isDiscrete_rationalNormOneSubgroup k G)
  let π := normOneProjection k G T i d.injective PUnit e d.central
  obtain ⟨R, hR, hsel⟩ := exists_similitudeOrbitSelector Γ θ.toMonoidHom ψ p (π '' K)
    θ.continuous hr hp (hk.image π.continuous)
  refine ⟨R, hR, ?_⟩
  rintro S U f hv hf Q hQ ha q ⟨h, hx⟩
  let y := twistedConj θ.toMonoidHom h q.val
  have hy : y ∈ π '' K := by
    let ρ := normalizedPositiveHaarMeasure k G T i d.injective PUnit e d.central
    change (∫ a, f.global (positivePointMap k G T i a * (y : A)) ∂ρ) ≠ 0 at hx
    obtain ⟨a, ha'⟩ := exists_ne_zero_of_integral_ne_zero hx
    refine ⟨_, hf (subset_tsupport _ ha'), ?_⟩
    rw [map_mul, normOneProjection_positivePointMap, one_mul, normOneProjection_normOne]
  obtain ⟨x, hxr, he⟩ := hsel q h hy
  have hxy : IsTwistedConjugate ⊤ ψ (p q.val) (p y) := by
    refine ⟨p h, trivial, ?_⟩
    simp only [y, twistedConj_apply, map_mul, map_inv]
    rw [← hp h]
    rfl
  exact hQ x _ (ha x hxr _ (subset_tsupport _
    (atFinite_ne_zero_of_average_ne_zero d f hv hx)) (he.trans hxy)) he

end Adelic
end Langlands.BaseChange.Unitary

import Langlands.Endoscopy.Weighted.PinningCoverExtension

noncomputable section
namespace Langlands.Endoscopy.Weighted.PinnedTorus
open Principal TwistedConjugacy LocalDuality
set_option maxHeartbeats 1000000

variable {Γ U U₁ V J J₁ H Y : Type*} [Group Γ] [CommGroup U] [CommGroup U₁] [CommGroup V]
  [Group J] [Group J₁] [Group H] [MulDistribMulAction Γ J] [MulDistribMulAction Γ J₁]
  [MulAction Γ Y] {B : TwistedSpace H Y} {π : J →* H} {π₁ : J₁ →* H}
  {C : TorusComplex Γ U V} {C₁ : TorusComplex Γ U₁ V} {f : C.Map C₁}
  {T : PinnedTorus C₁ B π₁}

/-- The two torus embeddings form a pullback on points. Only the conjugator
and the two based words have to be placed in the smaller group. -/
structure CoverRestriction (T : PinnedTorus C₁ B π₁) (f : C.Map C₁) (π : J →* H) where
  same : ∀ v, f.f₁ v = v
  φ : J →* J₁
  inj : Function.Injective φ
  equiv : ∀ σ : Γ, ∀ g, φ (σ • g) = σ • φ g
  projection : ∀ g, π₁ (φ g) = π g
  sc : U →* J
  sc_injective : Function.Injective sc
  torus : ∀ u, T.sc (f.f₀ u) = φ (sc u)
  preimage : ∀ g u, φ g = T.sc u → ∃ v, sc v = g
  conjugator : T.g ∈ φ.range
  coroot : ∀ σ, T.sc (T.r σ) ∈ φ.range
  word : ∀ σ, T.n σ ∈ φ.range
  regular : ∀ z, C₁.regular (f.f₀ ∘ z) → C.regular z

namespace CoverRestriction
variable (A : T.CoverRestriction f π)

def g : J := A.conjugator.choose

def n (σ : Γ) : J := (A.word σ).choose

theorem map_g : A.φ A.g = T.g := A.conjugator.choose_spec

theorem map_n (σ : Γ) : A.φ (A.n σ) = T.n σ := (A.word σ).choose_spec

def r (σ : Γ) : U :=
  (A.preimage _ _ (A.coroot σ).choose_spec).choose

theorem map_r (σ : Γ) : f.f₀ (A.r σ) = T.r σ := by
  apply T.sc_injective
  rw [A.torus]
  exact (congrArg A.φ (A.preimage _ _ (A.coroot σ).choose_spec).choose_spec).trans
    (A.coroot σ).choose_spec

theorem product (σ : Γ) : A.φ (A.sc (A.r σ) * A.n σ) = T.sc (T.r σ) * T.n σ := by
  rw [map_mul,← A.torus,A.map_r,A.map_n]

theorem discrepancy (σ : Γ) : A.φ (A.g⁻¹ * σ • A.g) = T.g⁻¹ * σ • T.g := by
  rw [map_mul,map_inv,A.equiv,A.map_g]

theorem coordinate (σ : Γ) : ∃ v, A.sc v = A.sc (A.r σ) * A.n σ * (A.g⁻¹ * σ • A.g) := by
  apply A.preimage _ (T.v σ)
  rw [map_mul,A.product,A.discrepancy,T.coord]

def v (σ : Γ) : U := (A.coordinate σ).choose

theorem map_v (σ : Γ) : f.f₀ (A.v σ) = T.v σ := by
  apply T.sc_injective
  rw [A.torus,show A.sc (A.v σ) = _ from (A.coordinate σ).choose_spec,
    map_mul,A.product,A.discrepancy,T.coord]

/-- Restrict every component, including the splitting cochain obtained
from the two lifted words. -/
def smaller : PinnedTorus C B π where
  sc := A.sc
  sc_injective := A.sc_injective
  sc_equivariant σ u := by
    apply A.inj
    rw [← A.torus,f.eq₀,T.sc_equivariant,A.torus,A.equiv]
  ad := T.ad
  ad_injective := T.ad_injective
  g := A.g
  e := T.e
  origin σ := by rw [← A.projection,A.discrepancy,T.origin]
  differential u := by
    have h := T.differential (f.f₀ u)
    rw [← f.comm,A.same,A.torus,A.projection] at h
    exact h
  ν := T.ν
  compatible σ := by
    have h := f.eq₁ σ T.ν
    rw [A.same,A.same] at h
    rw [h,T.compatible]
  rational := T.rational
  r := A.r
  n := A.n
  fixed σ := by rw [← A.projection,A.product,T.fixed]
  splitting σ τ := by
    apply A.inj
    rw [A.product,map_mul,map_inv,A.discrepancy,map_mul,A.equiv,A.product,
      map_mul,A.product,A.discrepancy,T.splitting]
  v := A.v
  coord σ := (A.coordinate σ).choose_spec
  regular := by
    apply A.regular
    rw [show f.f₀ ∘ A.v = T.v from funext A.map_v]
    exact T.regular

private theorem pinning_ext (S : PinnedTorus C₁ B π₁)
    (hs : T.sc = S.sc) (ha : T.ad = S.ad) (hg : T.g = S.g) (he : T.e = S.e)
    (hν : T.ν = S.ν) (hr : T.r = S.r) (hn : T.n = S.n) (hv : T.v = S.v) : T = S := by
  cases T
  cases S
  simp only at *
  subst_vars
  rfl

theorem extend (E : A.smaller.CoverExtension f π₁) (hφ : E.φ = A.φ) (hs : E.sc = T.sc) :
    T = E.pinning := by
  refine pinning_ext _ hs.symm rfl ?_ rfl rfl (funext fun σ => (A.map_r σ).symm)
    (funext fun σ => ?_) (funext fun σ => (A.map_v σ).symm)
  · change T.g = E.φ A.g
    rw [hφ,A.map_g]
  · change T.n σ = E.φ (A.n σ)
    rw [hφ,A.map_n]

end CoverRestriction
end Langlands.Endoscopy.Weighted.PinnedTorus

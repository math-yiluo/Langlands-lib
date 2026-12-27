import Langlands.Endoscopy.Weighted.RelativeCoverMap

/-! # Extending a pinning and projecting the dual Weil data -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

namespace PinnedTorus
variable {Γ U U₁ V J J₁ H Y : Type*} [Group Γ] [CommGroup U] [CommGroup U₁] [CommGroup V]
  [Group J] [Group J₁] [Group H] [MulDistribMulAction Γ J] [MulDistribMulAction Γ J₁]
  [MulAction Γ Y] {B : TwistedSpace H Y} {π : J →* H} {π₁ : J₁ →* H}
  {C : TorusComplex Γ U V} {C₁ : TorusComplex Γ U₁ V} {f : C.Map C₁} {t : PinnedTorus C B π}

/-- Enlarge the covering group keeping the adjoint group and torus.
The larger torus embedding is specified on all its points. -/
structure CoverExtension (t : PinnedTorus C B π) (f : C.Map C₁) (π₁ : J₁ →* H) where
  same : ∀ v, f.f₁ v = v
  φ : J →* J₁
  equiv : ∀ σ : Γ, ∀ g, φ (σ • g) = σ • φ g
  projection : ∀ g, π₁ (φ g) = π g
  sc : U₁ →* J₁
  inj : Function.Injective sc
  act : ∀ σ u, sc (C₁.act₀ σ u) = σ • sc u
  torus : ∀ u, sc (f.f₀ u) = φ (t.sc u)
  diff : ∀ u, t.ad (C₁.d u) = (B.ad t.e (π₁ (sc u)))⁻¹ * π₁ (sc u)

namespace CoverExtension
variable (R : CoverExtension t f π₁)

include R in
theorem adjoint (σ : Γ) (u : V) : C₁.act₁ σ u = C.act₁ σ u := by
  have h := f.eq₁ σ u
  rw [R.same,R.same] at h
  exact h.symm

/-- The two rational points have the same coordinates in the common
adjoint torus. The cochain in the larger covering torus is the image
of the cochain in the smaller one. -/
def pinning : PinnedTorus C₁ B π₁ where
  sc := R.sc
  sc_injective := R.inj
  sc_equivariant := R.act
  ad := t.ad
  ad_injective := t.ad_injective
  g := R.φ t.g
  e := t.e
  origin σ := by rw [← R.equiv,← map_inv,← map_mul,R.projection,t.origin]
  differential := R.diff
  ν := t.ν
  compatible σ := by rw [R.adjoint,t.compatible]
  rational := t.rational
  r := f.f₀ ∘ t.r
  n := R.φ ∘ t.n
  fixed σ := by simp only [Function.comp_apply,R.torus,← map_mul,R.projection,t.fixed]
  splitting σ τ := by
    simpa only [Function.comp_apply,R.torus,map_mul,map_inv,R.equiv] using
      congrArg R.φ (t.splitting σ τ)
  v := f.f₀ ∘ t.v
  coord σ := by simp only [Function.comp_apply,R.torus,t.coord,map_mul,map_inv,R.equiv]
  regular := f.regular _ t.regular

variable [TopologicalSpace Γ] {S X A S₁ X₁ A₁ : Type*}
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X]
  {x : MulAction.fixedPoints Γ X} [CommGroup A] [MulDistribMulAction Γ A]
  {p : LieSplitting S x A} {χ : LocallyConstantH1 Γ A →* ℂˣ} {z : ℂˣ}
  [Group S₁] [MulDistribMulAction Γ S₁] [MulAction Γ X₁] [MulAction S₁ X₁] [SMulDistribClass Γ S₁ X₁]
  {x₁ : MulAction.fixedPoints Γ X₁} [CommGroup A₁] [MulDistribMulAction Γ A₁]
  {p₁ : LieSplitting S₁ x₁ A₁} {χ₁ : LocallyConstantH1 Γ A₁ →* ℂˣ} {z₁ : ℂˣ}

/-- Agreement on the conjugator, coroot product and normalizer word
of the Lie splitting suffices for the relative comparison. -/
def relativeMap (i : OrbitEmbedding (p.orbit χ z) t)
    (i₁ : OrbitEmbedding (p₁.orbit χ₁ z₁) R.pinning)
    (hg : ∀ σ, R.φ (i.incl (p.r σ).val) = i₁.incl (p₁.r σ).val)
    (hn : ∀ σ, R.φ (i.incl (p.n σ)) = i₁.incl (p₁.n σ)) (hc : R.φ (i.incl p.g) = i₁.incl p₁.g) :
    RelativeCoverMap i i₁ f where
  φ := R.φ
  equiv := R.equiv
  torus u := by
    simp only [based,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
      pinning,map_mul,map_inv,R.torus]
  ambient σ := by
    simp only [basedWord,MulAut.conj_apply,pinning,Function.comp_apply,map_mul,map_inv]
  inner σ := by simp only [LieSplitting.basedWord,MulAut.conj_apply,map_mul,map_inv,hc,hn]
  outerRoot _ := rfl
  innerRoot σ := by
    apply R.inj
    rw [R.torus]
    exact (congrArg R.φ (i.restrict (p.r σ))).trans ((hg σ).trans (i₁.restrict (p₁.r σ)).symm)
  shift := 1
  discrepancy := by simp only [LieSplitting.discrepancy,pinning,map_mul,map_inv,hc,map_one,one_mul]
  point := by rw [R.same,map_one,mul_one]; rfl

end CoverExtension
end PinnedTorus

namespace WeilTorus
variable {W P Q Q₁ L M M₁ : Type*} [Group W] [CommGroup P] [CommGroup Q] [CommGroup Q₁]
  [Group L] [Group M] [Group M₁] [MulDistribMulAction W L] [MulDistribMulAction W M]
  [MulDistribMulAction W M₁] {D : TorusComplex W P Q} {D₁ : TorusComplex W P Q₁}
  {ρ : L →* M} {ρ₁ : L →* M₁} {Z₁ : WeilTorus D₁ ρ₁} {e : D₁.Map D}

/-- A quotient of the dual adjoint coordinates, leaving the group of
the two Weil lifts unchanged. -/
structure CoverProjection (Z₁ : WeilTorus D₁ ρ₁) (e : D₁.Map D) (ρ : L →* M) where
  same : ∀ u, e.f₀ u = u
  onto : Function.Surjective e.f₁
  ψ : M₁ →* M
  proj : ∀ g, ψ (ρ₁ g) = ρ g
  equiv : ∀ w : W, ∀ x, ψ (w • x) = w • ψ x
  θ : MulAut M
  twist : ∀ x, ψ (Z₁.θ x) = θ (ψ x)
  ad : Q →* M
  inj : Function.Injective ad
  torus : ∀ v, ad (e.f₁ v) = ψ (Z₁.ad v)

namespace CoverProjection
variable (R : CoverProjection Z₁ e ρ)

include R in
theorem action (w : W) (u : P) : D.act₀ w u = D₁.act₀ w u := by
  have h := e.eq₀ w u
  rw [R.same,R.same] at h
  exact h.symm

def weil : WeilTorus D ρ where
  sc := Z₁.sc
  sc_injective := Z₁.sc_injective
  ad := R.ad
  ad_injective := R.inj
  θ := R.θ
  differential u := by
    have h := e.comm u
    rw [R.same] at h
    rw [← h,R.torus,Z₁.differential,map_mul,map_inv,R.twist,R.proj]
  p := Z₁.p
  q := Z₁.q
  first := Z₁.first
  second := Z₁.second
  fixed w := by rw [← R.proj,← R.twist,Z₁.fixed]
  action w u := by rw [R.action,Z₁.action]
  action_ad w u := by
    obtain ⟨v,rfl⟩ := R.onto u
    rw [← e.eq₁,R.torus,R.torus,Z₁.action_ad,map_mul,map_mul,map_inv,R.equiv,R.proj]
  s := e.f₁ Z₁.s
  comm u := by rw [R.torus,← R.proj,← map_mul,Z₁.comm,map_mul]
  stabilizes w := by
    simpa only [R.torus,map_mul,R.equiv,R.twist,R.proj] using congrArg R.ψ (Z₁.stabilizes w)
  t := Z₁.t
  coord := Z₁.coord
  regular := by simpa only [Function.comp_def,R.same] using e.regular _ Z₁.regular

def coverMap : WeilCoverMap Z₁ R.weil e where
  φ := MonoidHom.id _
  torus u := by rw [R.same]; rfl
  shift := 1
  first _ := rfl
  second _ := by simp [weil]
  point := by simp [weil]
  comm := by simp

end CoverProjection
end WeilTorus
end Langlands.Endoscopy.Weighted

import Langlands.Endoscopy.Cover.HyperParameter

/-! # Finite torus coordinates for a central presentation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Cover

universe u v

section
variable {Γ B M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup B] [AddCommGroup M]
  {β : Representation ℤ Γ B} {υ : Representation ℤ Γ M}

/-- A normalized locally constant `n`th root on the dual torus. -/
def IsPowerRoot (h : β.IntertwiningMap υ) (n : ℕ) (b : Γ → AnalyticDual υ)
    (k : Γ → AnalyticDual β) : Prop :=
  IsLocallyConstant k ∧ k 1 = 1 ∧ ∀ σ, k σ ^ n = analyticPull h (b σ)

/-- The central label restricted to this torus, corrected by the positive
coboundary of the root. -/
def IsTorusCoordinate (h : β.IntertwiningMap υ) (t : TwoCocycle υ)
    (k : Γ → AnalyticDual β) (s : TwoCocycle β) : Prop :=
  ∀ σ δ, analyticPull h (lCocycle t (σ,δ)) =
    lCocycle s (σ,δ) * k (σ*δ) * (k σ * (σ • k δ))⁻¹
end

/-- Even if the central two-cocycle has larger order, its `n`th power admits
an explicit trivialization. Choose roots on each torus to recover labels
killed by `n` and cochains with the same ordinary power. -/
def HyperPowerStatement : Prop :=
  ∀ {Γ Y N M : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [AddCommGroup Y] [AddCommGroup N] [AddCommGroup M] {ρ : Representation ℤ Γ Y}
    {τ : Representation ℤ Γ N} {υ : Representation ℤ Γ M}
    (f : τ.IntertwiningMap ρ) (g : ρ.IntertwiningMap υ),
    IsLocallyConstant ρ → Function.Injective f.toLinearMap → Function.Surjective g.toLinearMap →
    LinearMap.ker g.toLinearMap = LinearMap.range f.toLinearMap →
    ∀ (n : ℕ) [NeZero n] (p : HyperCocycle f) (l : Γ → DualPoints Y) (t : TwoCocycle υ),
    p ^ n = 1 → IsAdjointLift p l → IsCentralFactor g p l t →
    ∃ (b : Γ → AnalyticDual υ), IsLocallyConstant b ∧ b 1 = 1 ∧
      (∀ σ, analyticPull g (b σ) = ((AnalyticDual.character ρ).symm (l σ)) ^ n) ∧
      (∀ σ δ, b (σ*δ) = b σ * (σ • b δ) * lCocycle (t ^ n) (σ,δ)) ∧
      ∀ {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ) (u : ParameterCochain t q),
        ∃ z : ordinaryCocycles υ q, (∀ w, z.val w = u.val w ^ n / b (q w)) ∧
          (∀ (v : HyperParameter p q),
            (∀ w, analyticPull g (u.val w) = v.val.val w * (AnalyticDual.character ρ).symm (l (q w))) →
            ∀ w, analyticPull g (z.val w) = v.val.val w ^ n) ∧
          ∀ {B : Type u} [AddCommGroup B] [IsAddTorsionFree B] {β : Representation ℤ Γ B}
            (h : β.IntertwiningMap υ), IsLocallyConstant β →
            (∃ k, IsPowerRoot h n b k) ∧
            ∀ k, IsPowerRoot h n b k →
              (∃! s, IsTorusCoordinate h t k s) ∧
              ∀ s, IsTorusCoordinate h t k s → s ^ n = 1 ∧
                ∃ a : ParameterCochain s q,
                  (∀ w, analyticPull h (u.val w) = a.val w * k (q w)) ∧
                  ∀ w, analyticPull h (z.val w) = a.val w ^ n

end Langlands.Endoscopy.Cover

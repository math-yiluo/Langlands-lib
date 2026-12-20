import Langlands.Endoscopy.Weighted.OrbitComparison
import Langlands.Endoscopy.Weighted.UnramifiedCocycle

/-! # Splitting cocycle and Lie transfer on the stable orbit -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {Γ S Y A : Type*} [Group Γ] [TopologicalSpace Γ] [Group S] [MulDistribMulAction Γ S]
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y] {x : MulAction.fixedPoints Γ Y}
  [CommGroup A] [MulDistribMulAction Γ A]

/-- Splitting data on the simply connected group, in coordinates `A` for
the stabilizer. `g` takes the torus pinning to the rational pinning. The
coroot and Springer terms `r,n` satisfy the splitting identity for the
pinned action. -/
structure LieSplitting (S : Type*) [Group S] [MulDistribMulAction Γ S] [MulAction S Y]
    [SMulDistribClass Γ S Y] (x : MulAction.fixedPoints Γ Y) (A : Type*)
    [CommGroup A] [MulDistribMulAction Γ A] where
  h : ∀ g : S, IsLocallyConstant (fun σ : Γ => σ • g)
  e : isotropy S x ≃* A
  he : ∀ (σ : Γ) a, e (σ • a) = σ • e a
  g : S
  r : Γ → isotropy S x
  n : Γ → S
  lc : IsLocallyConstant (fun σ => (r σ).val * n σ)
  splitting : ∀ σ τ, (r (σ * τ)).val * n (σ * τ) =
    (r σ).val * n σ * (g⁻¹ * σ • g) * (σ • ((r τ).val * n τ)) * (g⁻¹ * σ • g)⁻¹
  mem : ∀ σ, (r σ).val * n σ * (g⁻¹ * σ • g) ∈ isotropy S x

namespace LieSplitting
variable (p : LieSplitting S x A)

def raw (σ : Γ) : isotropy S x := ⟨_, p.mem σ⟩

theorem raw_cocycle (σ τ : Γ) : p.raw (σ * τ) = p.raw σ * σ • p.raw τ := by
  apply Subtype.ext
  change (p.r (σ * τ)).val * p.n (σ * τ) * (p.g⁻¹ * (σ * τ) • p.g) =
    (p.r σ).val * p.n σ * (p.g⁻¹ * σ • p.g) *
      σ • ((p.r τ).val * p.n τ * (p.g⁻¹ * τ • p.g))
  rw [p.splitting]
  simp only [smul_mul', smul_inv', mul_smul]
  group

theorem raw_lc : IsLocallyConstant p.raw := by
  apply IsLocallyConstant.desc _ Subtype.val _ Subtype.val_injective
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 p.lc σ,
    (IsLocallyConstant.iff_eventually_eq _).1 (p.h p.g) σ] with τ hr hg
  exact congrArg₂ (· * ·) hr (congrArg (p.g⁻¹ * ·) hg)

/-- The inverse of the splitting cocycle, for pairing at the dual element
in the left transporter convention. -/
def inverse : Cocycle Γ A := invCocycle (mapCocycle p.e.toMonoidHom p.he ⟨p.raw, p.raw_cocycle⟩)

theorem inverse_lc : IsLocallyConstant p.inverse.val := p.raw_lc.comp (fun a => (p.e a)⁻¹)

/-- The explicit Lie root product `L` excludes the discriminant. -/
def orbit (χ : LocallyConstantH1 Γ A →* ℂˣ) (L : ℂˣ) : LieOrbitFactor S x A where
  h := p.h
  e := p.e
  he := p.he
  χ := χ
  base := L * χ (lcClass p.inverse p.inverse_lc)

variable (χ : LocallyConstantH1 Γ A →* ℂˣ) (L : ℂˣ)

theorem base : ((p.orbit χ L).base : ℂ) = (L : ℂ) * (χ (lcClass p.inverse p.inverse_lc) : ℂ) := rfl

/-- The inverse splitting cocycle in coordinates transported by `a`. -/
def atTransporter (a : Transporter S x) : Cocycle Γ A :=
  mulCocycle p.inverse (mapCocycle p.e.toMonoidHom p.he (transporterCocycle S x a))

theorem atTransporter_lc (a : Transporter S x) : IsLocallyConstant (p.atTransporter a).val := by
  have h := OrbitEmbedding.locallyConstant (p.orbit 1 1) a
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ => ?_
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 p.inverse_lc σ,
    (IsLocallyConstant.iff_eventually_eq _).1 h σ] with τ h₁ h₂
  exact congrArg₂ (· * ·) h₁ h₂

/-- Direct pinning formula at the new point, where the conjugator to the
rational pinning is `g * a⁻¹`. -/
theorem coord (a : Transporter S x) (σ : Γ) :
    a.val * (p.e.symm ((p.atTransporter a).val σ)).val * a.val⁻¹ =
      (a.val * ((p.r σ).val * p.n σ) * a.val⁻¹ *
        ((p.g * a.val⁻¹)⁻¹ * σ • (p.g * a.val⁻¹)))⁻¹ := by
  change a.val * (p.e.symm ((p.e (p.raw σ))⁻¹ * p.e ((transporterCocycle S x a).val σ))).val *
    a.val⁻¹ = _
  rw [mul_comm (p.e (p.raw σ))⁻¹, map_mul, map_inv, MulEquiv.symm_apply_apply,
    MulEquiv.symm_apply_apply]
  change a.val * ((a.val⁻¹ * σ • a.val) * ((p.r σ).val * p.n σ * (p.g⁻¹ * σ • p.g))⁻¹) *
    a.val⁻¹ = _
  rw [smul_mul', smul_inv']
  group

theorem value (a : Transporter S x) :
    (p.orbit χ L).value a = L * χ (lcClass (p.atTransporter a) (p.atTransporter_lc a)) := by
  change (L * χ (lcClass p.inverse p.inverse_lc)) * χ ((p.orbit χ L).classOf a) = _
  rw [mul_assoc, ← map_mul]
  rfl

variable [CompactSpace Γ] {A₁ Q : Type*} [Group A₁] [Group Q] {φ : Monoid.End Q}

/-- Integral unramified splitting data give the neutral class by Lang's
theorem on the completed points. -/
theorem class_one (I : IntegralFrobenius Γ A₁ φ) (hl : LangSurjective φ) (f : A₁ →* A)
    (hf : Function.Injective f) (he : ∀ σ a, f (I.act σ a) = σ • (f a))
    (hint : ∀ σ, p.e (p.raw σ) ∈ Set.range f)
    (hi : ∀ i ∈ I.inertia, p.raw i = 1) : lcClass p.inverse p.inverse_lc = 1 := by
  choose z hz using hint
  have hlc : IsLocallyConstant z := by
    apply IsLocallyConstant.desc _ f _ hf
    rw [show f ∘ z = p.e ∘ p.raw from funext hz]
    exact p.raw_lc.comp p.e
  have hc (σ τ : Γ) : z (σ * τ) = z σ * I.act σ (z τ) := by
    apply hf
    rw [map_mul, he, hz, hz, hz, p.raw_cocycle, map_mul, p.he]
  have hi' (i : Γ) (h : i ∈ I.inertia) : z i = 1 := by
    apply hf
    rw [hz, hi i h, map_one, map_one]
  obtain ⟨a, ha⟩ := I.boundary z hlc hc hi' hl
  apply Subtype.ext
  symm
  refine Quotient.sound ⟨(f a)⁻¹, fun σ => ?_⟩
  change (p.e (p.raw σ))⁻¹ = (f a)⁻¹⁻¹ * 1 * σ • (f a)⁻¹
  rw [← hz, ha, map_mul, map_inv, he, mul_inv, mul_one, smul_inv']

end LieSplitting
end Langlands.Endoscopy.Weighted

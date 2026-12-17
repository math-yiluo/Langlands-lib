import Langlands.Endoscopy.Principal.TorusComplex
import Mathlib.Tactic.Group

/-! # The geometric representative in principal twisted transfer -/

namespace Langlands.Endoscopy.Principal

universe u v w

/-- Rational and geometric point maps for `G → D`, with the simply connected
cover of the derived group on geometric points. `θ` is the pinned twist. -/
structure GeometricQuotient (Γ : Type u) {G D : Type v} [Group Γ] [Group G] [CommGroup D]
    (q : G →* D) (θ : MulAut G) (θD : MulAut D) where
  Gbar : Type w
  Dbar : Type w
  Gsc : Type w
  [groupGbar : Group Gbar]
  [groupDbar : CommGroup Dbar]
  [groupGsc : Group Gsc]
  actG : Γ →* MulAut Gbar
  actD : Γ →* MulAut Dbar
  actSc : Γ →* MulAut Gsc
  baseG : G →* Gbar
  baseD : D →* Dbar
  baseG_inj : Function.Injective baseG
  baseD_inj : Function.Injective baseD
  fixedG : ∀ σ x, actG σ (baseG x) = baseG x
  fixedD : ∀ σ x, actD σ (baseD x) = baseD x
  qbar : Gbar →* Dbar
  base_q : ∀ x, qbar (baseG x) = baseD (q x)
  q_equivariant : ∀ σ x, qbar (actG σ x) = actD σ (qbar x)
  sc : Gsc →* Gbar
  sc_equivariant : ∀ σ x, sc (actSc σ x) = actG σ (sc x)
  exact_sc : ∀ x, qbar x = 1 ↔ x ∈ Set.range sc
  θbar : MulAut Gbar
  θsc : MulAut Gsc
  θ_base : ∀ x, θbar (baseG x) = baseG (θ x)
  θ_act : ∀ σ x, θbar (actG σ x) = actG σ (θbar x)
  θ_sc : ∀ x, θbar (sc x) = sc (θsc x)
  θ_q : ∀ x, q (θ x) = θD (q x)

attribute [instance] GeometricQuotient.groupGbar GeometricQuotient.groupDbar
  GeometricQuotient.groupGsc

variable {Γ : Type u} {G D : Type v} [Group Γ] [Group G] [CommGroup D]
  {q : G →* D} {θ : MulAut G} {θD : MulAut D}

namespace GeometricQuotient

variable (Q : GeometricQuotient Γ q θ θD)

theorem q_sc (x : Q.Gsc) : Q.qbar (Q.sc x) = 1 :=
  (Q.exact_sc _).mpr ⟨x, rfl⟩

/-- An arbitrary twisted conjugator can contribute a nontrivial quotient. -/
theorem q_twisted (x : Q.Gbar) (δ : G) :
    Q.qbar (x⁻¹ * Q.baseG δ * Q.θbar x) =
      (Q.qbar x)⁻¹ * Q.baseD (q δ) * Q.qbar (Q.θbar x) := by
  rw [map_mul, map_mul, map_inv, Q.base_q]

/-- For a conjugator lifted to the simply connected cover both outer
factors become trivial. The right side exhibits the rational point. -/
theorem q_twisted_sc (g : Q.Gsc) (δ : G) :
    Q.qbar ((Q.sc g)⁻¹ * Q.baseG δ * Q.θbar (Q.sc g)) = Q.baseD (q δ) := by
  rw [Q.q_twisted, Q.θ_sc, Q.q_sc, Q.q_sc, inv_one, one_mul, mul_one]

end GeometricQuotient

variable [TopologicalSpace Γ] {H : Type v} [Group H]

/-- Point data extracted from related regular elements with fixed admissible
isomorphism `S ≃ Tθ`. The norm is on geometric points. -/
structure RelatedTori (Q : GeometricQuotient.{u,v,w} Γ q θ θD) (γ : H) (δ : G) where
  T : Type w
  Tsc : Type w
  Tθ : Type w
  S : Type w
  Hbar : Type w
  [groupT : CommGroup T]
  [groupTsc : CommGroup Tsc]
  [groupTθ : CommGroup Tθ]
  [groupS : CommGroup S]
  [groupHbar : Group Hbar]
  actT : Γ →* MulAut T
  actTsc : Γ →* MulAut Tsc
  actTθ : Γ →* MulAut Tθ
  actS : Γ →* MulAut S
  actH : Γ →* MulAut Hbar
  baseH : H →* Hbar
  baseH_inj : Function.Injective baseH
  fixedH : ∀ σ x, actH σ (baseH x) = baseH x
  iT : T →* Q.Gbar
  iSc : Tsc →* Q.Gsc
  iS : S →* Hbar
  iT_inj : Function.Injective iT
  iSc_inj : Function.Injective iSc
  iS_inj : Function.Injective iS
  iT_act : ∀ σ t, iT (actT σ t) = Q.actG σ (iT t)
  iSc_act : ∀ σ t, iSc (actTsc σ t) = Q.actSc σ (iSc t)
  iS_act : ∀ σ t, iS (actS σ t) = actH σ (iS t)
  π : Tsc →* T
  π_act : ∀ σ t, π (actTsc σ t) = actT σ (π t)
  iT_π : ∀ t, iT (π t) = Q.sc (iSc t)
  θT : MulAut T
  θTsc : MulAut Tsc
  θT_act : ∀ σ t, θT (actT σ t) = actT σ (θT t)
  θTsc_act : ∀ σ t, θTsc (actTsc σ t) = actTsc σ (θTsc t)
  iT_θ : ∀ t, iT (θT t) = Q.θbar (iT t)
  π_θ : ∀ t, π (θTsc t) = θT (π t)
  norm : T →* Tθ
  norm_surj : Function.Surjective norm
  norm_ker : ∀ t, norm t = 1 ↔ t ∈ Set.range (TorusComplex.oneSub θT)
  norm_act : ∀ σ t, norm (actT σ t) = actTθ σ (norm t)
  iso : S ≃* Tθ
  iso_act : ∀ σ x, iso (actS σ x) = actTθ σ (iso x)
  g : Q.Gsc
  δStar : T
  twisted : iT δStar = (Q.sc g)⁻¹ * Q.baseG δ * Q.θbar (Q.sc g)
  γS : S
  γ_image : iS γS = baseH γ
  related : iso γS = norm δStar
  z : Γ → Tsc
  z_lc : IsLocallyConstant z
  z_eq : ∀ σ, iSc (z σ) = g⁻¹ * Q.actSc σ g

attribute [instance] RelatedTori.groupT RelatedTori.groupTsc RelatedTori.groupTθ
  RelatedTori.groupS RelatedTori.groupHbar

namespace RelatedTori

variable {Q : GeometricQuotient Γ q θ θD} {γ : H} {δ : G} (R : RelatedTori Q γ δ)

/-- The rationality of the norm follows from the admissible isomorphism. -/
theorem norm_fixed (σ : Γ) : R.actTθ σ (R.norm R.δStar) = R.norm R.δStar := by
  rw [← R.related, ← R.iso_act]
  apply congrArg R.iso
  apply R.iS_inj
  rw [R.iS_act, R.γ_image, R.fixedH]

/-- Galois complex in degrees zero and one. -/
def complex : TorusComplex Γ R.Tsc R.T :=
  .twisted R.actTsc R.actT R.θTsc R.π R.θTsc_act R.π_act IsLocallyConstant

/-- Map to the geometric points of `D` in degree one. -/
def project : R.complex.Map (TorusComplex.points Q.actD) :=
  R.complex.projection Q.actD (Q.qbar.comp R.iT)
    (fun σ t => by
      change Q.qbar (R.iT (R.actT σ t)) = Q.actD σ (Q.qbar (R.iT t))
      rw [R.iT_act, Q.q_equivariant])
    (fun t => by
      change Q.qbar (R.iT (R.π _)) = 1
      rw [R.iT_π, Q.q_sc])

/-- The pair `(z⁻¹, δ*)` for the chosen conjugator. -/
def representative : (Γ → R.Tsc) × R.T := (fun σ => (R.z σ)⁻¹, R.δStar)

theorem z_mul (σ τ : Γ) : R.z (σ * τ) = R.z σ * R.actTsc σ (R.z τ) := by
  apply R.iSc_inj
  rw [map_mul, R.iSc_act, R.z_eq, R.z_eq, R.z_eq, map_mul, MulAut.mul_apply,
    map_mul, map_inv, mul_assoc, mul_inv_cancel_left]

theorem act_star (σ : Γ) :
    R.actT σ R.δStar = (R.π (R.z σ))⁻¹ * R.δStar * R.θT (R.π (R.z σ)) := by
  apply R.iT_inj
  rw [R.iT_act, map_mul, map_mul, map_inv, R.iT_θ, R.iT_π, R.z_eq, R.twisted,
    map_mul, map_mul, map_inv, Q.fixedG, ← Q.θ_act, ← Q.sc_equivariant, map_mul,
    map_inv, map_mul, map_inv]
  group

/-- Check both cycle conditions in the given coordinates. -/
theorem cycle : R.complex.IsCycle R.representative := by
  refine ⟨R.z_lc.comp (fun t => t⁻¹), fun σ τ => ?_, fun σ => ?_⟩
  · change (R.z (σ * τ))⁻¹ = (R.z σ)⁻¹ * R.actTsc σ (R.z τ)⁻¹
    rw [R.z_mul, map_inv, mul_inv_rev, mul_comm]
  · change R.π ((R.z σ)⁻¹ * (R.θTsc (R.z σ)⁻¹)⁻¹) = R.δStar⁻¹ * R.actT σ R.δStar
    rw [map_inv, inv_inv, map_mul, map_inv, R.π_θ, R.act_star]
    simp [mul_comm, mul_left_comm]

/-- The projection is exactly the representative of the rational point `q δ`. -/
theorem projected : R.project.push R.representative = (1, Q.baseD (q δ)) := by
  refine Prod.ext (Subsingleton.elim _ _) ?_
  change Q.qbar (R.iT R.δStar) = Q.baseD (q δ)
  rw [R.twisted, Q.q_twisted_sc]

/-- Descent in the abelian quotient, including uniqueness of the descended point. -/
theorem descends :
    (∀ σ, Q.actD σ (Q.qbar (R.iT R.δStar)) = Q.qbar (R.iT R.δStar)) ∧
    ∀ d, Q.baseD d = Q.qbar (R.iT R.δStar) ↔ d = q δ := by
  rw [R.twisted, Q.q_twisted_sc]
  exact ⟨fun σ => Q.fixedD σ _, fun d => Q.baseD_inj.eq_iff⟩

end RelatedTori
end Langlands.Endoscopy.Principal

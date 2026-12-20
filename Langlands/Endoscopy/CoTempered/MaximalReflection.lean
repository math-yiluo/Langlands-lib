import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Endoscopy.GenericIntertwining.ClassicalMaximal
import Langlands.Representation.Smooth.Definitions

/-! # Regularity and inverse of the maximal reflection at the unitary parameter

The normalized operator `R_P(w_u, π_GL|det|^s ⊠ π_0, ψ_{M,s})` of AGIKMS §1.7 and
§6.5 is the Weyl integral with the Tits representative, divided by the scalar
normalizer `λ(w) γ_A(0, ψ_{M,s}, ρ^∨, ψ_F)^{-1}` and continued in `s`. This file
states that Arthur's multiplicativity and adjoint relation for the reflection make
this operator regular at `s = 0` and invertible there. See the paired Markdown.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MaximalReflection
open Filter _root_.Topology MeasureTheory
open Langlands.Endoscopy.GenericIntertwining

universe u v

section
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The Tits lifting `w̃ = ls · ε` of a Weyl element of `D` as a lift. `ls` is the
Langlands–Shelstad representative of `w_T`, or of `w_T ε⁻¹` when the group is the
full even orthogonal group and `det w = -1`; in all other cases `ε = 1`. -/
def titsLift (D : Parabolic G) (ls ε : G)
    (h : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M) : Lift D D :=
  ⟨ls * ε, h⟩

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}

/-- The line `π_s(m) = e^{s a(m)} π_0(m)` through `π_0`. -/
def IsLine (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ) : Prop :=
  ∀ (s : ℂ) (m : D.M), π s m = Complex.exp (s * a m) • π 0 m

/-- `b` is a Hermitian inner product, conjugate-linear in its first argument. -/
def IsInner (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  (∀ v v' : V, starRingEnd ℂ (b v v') = b v' v) ∧ ∀ v : V, v ≠ 0 → 0 < (b v v).re

end

/-- The punctured imaginary axis near `0`. -/
def imaginaryAxis : Filter ℂ :=
  𝓝[{s : ℂ | s.re = 0} \ {0}] 0

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V] {D : Parabolic G}

/-- The pairing `⟨f, f'⟩ = ∫_K b(f(k), f'(k)) dk` of the compact model. -/
def pairing [MeasurableSpace G] (K : Subgroup G) (ν : Measure G)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (σ : Representation ℂ D.M V) (f f' : D.sections σ) : ℂ :=
  ∫ k in (K : Set G), b (D.eval σ f k) (D.eval σ f' k) ∂ν

/-- The scalar coefficient `s ↦ ω((T_s f_s)(g))` of an operator family along a
family of sections. -/
def coeff {σ τ : ℂ → Representation ℂ D.M V}
    (T : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s))) (f : ∀ s, D.sections (σ s))
    (g : G) (ω : Module.Dual ℂ V) (s : ℂ) : ℂ :=
  ω (D.eval (τ s) (T s (f s)) g)

/-- Along flat families of sections every coefficient is meromorphic at `0`, and the
operator at `0` is the value of the continuation wherever a coefficient has a limit. -/
structure Continued (K : Subgroup G) {σ τ : ℂ → Representation ℂ D.M V}
    (T : ∀ s, (D.ind (σ s)).IntertwiningMap (D.ind (τ s))) : Prop where
  meromorphic : ∀ f, Flat D K σ f → ∀ g ω, MeromorphicAt (coeff T f g ω) 0
  value : ∀ f, Flat D K σ f → ∀ g ω (c : ℂ),
    Tendsto (coeff T f g ω) (𝓝[≠] 0) (𝓝 c) → coeff T f g ω 0 = c

/-- `R` is the normalized Weyl operator `r(s)⁻¹ J(s)`: on the open region `A`, `J(s)`
is the absolutely convergent integral with representative `w.rep` and measure `μ`,
and the coefficients of `R` are meromorphic on the connected open set `S ⊇ A ∪ {0}`. -/
structure Normalized (K : Subgroup G) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    [MeasurableSpace w.domain] (μ : Measure w.domain) (r : ℂ → ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind (w.act (π s)))) (S A : Set ℂ) : Prop
    extends Continued K R where
  openSet : IsOpen S
  connected : IsPreconnected S
  zero : (0 : ℂ) ∈ S
  region : A ⊆ S
  openRegion : IsOpen A
  nonempty : A.Nonempty
  integral : ∀ s ∈ A, ∃ J : (D.ind (π s)).IntertwiningMap (D.ind (w.act (π s))),
    w.Realizes (π s) μ J ∧ ∀ f, R s f = (r s)⁻¹ • J f
  meromorphicOn : ∀ f, Flat D K π f → ∀ g ω, MeromorphicOn (coeff R f g ω) S

/-- AGIKMS Theorem 6.5.1, Step 4, maximal case: the normalized operator
`R(s) = R_P(w_u, π_GL|det|^s ⊠ π_0, ψ_{M,s})`, with the Tits representative and the
normalizer `λ(w) γ_A(0, ψ_{M,s}, ρ^∨, ψ_F)^{-1}` of the classical maximal step `x`, is
regular at `0`, as is the reverse operator `R'(s)`, and `R(0)` is bijective, with
inverse `e(0) R'(0)`, and unitary up to `e(0)`. The inputs are
Arthur (2013), Proposition 2.3.1, and Mok (arXiv:1206.0882v5), Proposition 3.3.1, for Arthur's
normalization `e(s) R(s)` and its reverse `R'(s)`: (a) they are inverse to each other
near `0`, and (b) they are adjoint on the punctured imaginary axis. -/
def MaximalReflectionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G)
    (ls ε : G) (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    [MeasurableSpace (titsLift D ls ε hw).domain] (μ : Measure (titsLift D ls ε hw).domain)
    (x : ClassicalMaximal) (e : ℂ → ℂ) (S A : Set ℂ)
    (R : ∀ s, (D.ind (π s)).IntertwiningMap (D.ind ((titsLift D ls ε hw).act (π s))))
    (R' : ∀ s, (D.ind ((titsLift D ls ε hw).act (π s))).IntertwiningMap (D.ind (π s))),
    IsCompact (K : Set G) → IsOpen (K : Set G) →
    (∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val) → ν.IsHaarMeasure →
    IsLine π a → Continuous a → (∀ m m' : D.M, a (m * m') = a m + a m') →
    IsAdmissible (D.ind (π 0)) → IsAdmissible (D.ind ((titsLift D ls ε hw).act (π 0))) →
    IsInner b →
    (∀ (z : ℂ) (f₁ : D.sections (π z)), ∃ f, Flat D K π f ∧ f z = f₁) →
    (∀ (z : ℂ) (g₁ : D.sections ((titsLift D ls ε hw).act (π z))),
      ∃ g, Flat D K (fun s => (titsLift D ls ε hw).act (π s)) g ∧ g z = g₁) →
    Normalized K (titsLift D ls ε hw) π μ (fun s => (x.step 1 one_ne_zero).normalizer s)
      R S A →
    AnalyticAt ℂ e 0 → e 0 ≠ 0 → Continued K R' →
    (∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ f, R' s (e s • R s f) = f) ∧ ∀ g, e s • R s (R' s g) = g) →
    (∀ᶠ s in imaginaryAxis, ∀ f g,
      pairing K ν b _ (e s • R s f) g = pairing K ν b _ f (R' s g)) →
    (∀ f, Flat D K π f → ∀ l : Module.Dual ℂ (K → V),
      AnalyticAt ℂ (fun s => l (fun k : K =>
        D.eval ((titsLift D ls ε hw).act (π s)) (R s (f s)) k)) 0) ∧
    (∀ g, Flat D K (fun s => (titsLift D ls ε hw).act (π s)) g →
      ∀ l : Module.Dual ℂ (K → V),
      AnalyticAt ℂ (fun s => l (fun k : K => D.eval (π s) (R' s (g s)) k)) 0) ∧
    Function.Bijective (R 0) ∧
    (∀ f, R' 0 (e 0 • R 0 f) = f) ∧ (∀ g, e 0 • R 0 (R' 0 g) = g) ∧
    ∀ f f', pairing K ν b _ (e 0 • R 0 f) (e 0 • R 0 f') = pairing K ν b _ f f'

end Langlands.Endoscopy.CoTempered.MaximalReflection

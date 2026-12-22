import Langlands.Stabilization.Geometric.LocalEpsilon
import Langlands.Stabilization.Ordinary.Local.GermCancellation

/-! # The germ cancellations of Arthur III §3 composed with the Shalika expansions -/

noncomputable section
open Filter
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false

universe u v t w z j

namespace Langlands.Stabilization.Geometric

variable {A : Tests.{u,v}}

/-- The singular coefficients as a linear form on the local dual: the linear form taking the
basis vector `b k` to the coefficient `d k`. -/
def singularForm {L : Filter A.Index} {J : Type j} (b : Module.Basis J ℂ (geometricAt A L))
    (d : J → ℂ) : geometricAt A L →ₗ[ℂ] ℂ :=
  b.constr ℂ d

theorem singularForm_basis {L : Filter A.Index} {J : Type j}
    (b : Module.Basis J ℂ (geometricAt A L)) (d : J → ℂ) (k : J) :
    singularForm b d (b k) = d k :=
  b.constr_basis ℂ d k

/-- A finite combination of functions that are, near the class, the Shalika coordinates in
a basis of the local dual is, near the class, the value at the germ of a linear form on the
local dual: the form taking the basis vectors to the coefficients. -/
theorem eventuallyEq_singularForm_germAt {L : Filter A.Index} {J : Type j} [Fintype J]
    (b : Module.Basis J ℂ (geometricAt A L)) {g : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A L g)
    (G : J → A.Index → ℂ)
    (shalika : ∀ k, G k =ᶠ[L] fun i => Ordinary.Local.shalikaCoord b hg i k) (d : J → ℂ) :
    (fun i => ∑ k, G k i * d k) =ᶠ[L] fun i => singularForm b d (germAt hg i) := by
  have hall : ∀ᶠ i in L, ∀ k, G k i = Ordinary.Local.shalikaCoord b hg i k :=
    eventually_all.2 shalika
  filter_upwards [hall] with i hi
  rw [apply_germAt_eq_sum b hg]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hi k, singularForm_basis]

/-- Arthur, *A stable trace formula III*, (3.3)–(3.4) at one class and one test: if the
regular difference `φ` has the germ expansion `expansion` (the difference of the expansions
of the two weighted orbital integrals), the ordinary cancellation applies, and the germs at
the Levi `m` are the Shalika coordinates of `m` in a basis `b` of the local dual indexed
by `rational`, then `φ` is near the class the value at the germ of one linear form on the
local dual. This is the hypothesis `expansion` of `epsilon_construction`. -/
theorem ordinary_expansion (hC : Ordinary.Local.OrdinaryGermCancellationStatement.{v,t,w})
    {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A F g₀)
    (Λ : Type t) [Fintype Λ] (m a : Λ) (hma : m ≠ a)
    (R : Λ → Type w) [∀ l, Fintype (R l)] (rational : Finset (R m))
    (b : Module.Basis rational ℂ (geometricAt A F))
    (central : Prop) (ell : Set (R a))
    (g gE : ∀ l, R l → A.Index → ℂ) (c cE : ∀ l, R l → ℂ) (φ : A.Index → ℂ)
    (expansion : φ =ᶠ[F] fun x => ∑ l, ∑ r, (gE l r x * cE l r - g l r x * c l r))
    (shalika : ∀ r : rational, g m r =ᶠ[F] fun x => Ordinary.Local.shalikaCoord b hg x r)
    (proper_germ : ∀ l, l ≠ a → ∀ r, gE l r =ᶠ[F] g l r)
    (rational_germ : ∀ r, r ∉ rational → g m r =ᶠ[F] 0)
    (larger_coeff : ∀ l, l ≠ m → l ≠ a → ∀ r, cE l r = c l r)
    (top_coeff : ∀ r, cE a r = c a r)
    (noncentral_germ : ¬central → ∀ r, gE a r =ᶠ[F] g a r)
    (elliptic_germ : central → ∀ r ∈ ell, gE a r =ᶠ[F] g a r)
    (parabolic_coeff : central → ∀ r ∉ ell, c a r = 0) :
    φ =ᶠ[F] fun x => singularForm b (fun r : rational => cE m r - c m r) (germAt hg x) := by
  have hcanc := hC A.Index F Λ m a hma R rational central ell g gE c cE proper_germ
    rational_germ larger_coeff top_coeff noncentral_germ elliptic_germ parabolic_coeff
  refine expansion.trans (hcanc.trans ?_)
  refine EventuallyEq.trans (Eventually.of_forall fun x => ?_)
    (eventuallyEq_singularForm_germAt b hg (fun r x => g m r x) shalika fun r => cE m r - c m r)
  exact (Finset.sum_coe_sort rational fun r => g m r x * (cE m r - c m r)).symm

/-- Arthur, *A stable trace formula III*, (3.5)–(3.7) at one class and one test: if the
stable difference `φ` has the expansion (3.5) plus (3.6), the stable cancellation applies,
and the germs `k m e₀` at the Levi with its datum `e₀` are the Shalika coordinates in a
basis `b` of the stable local dual, then `φ` is near the class the value at the germ of
one linear form on the local dual. -/
theorem stable_expansion (hC : Ordinary.Local.StableGermCancellationStatement.{v,t,w,z})
    {F : Filter A.Index} {g₀ : Dist A →ₗ[ℂ] Dist A} (hg : IsGerm A F g₀)
    (D : Type w) [Fintype D] (central maximal unstable : Prop) (ell stable : Set D)
    (h : D → A.Index → ℂ) (τ : D → ℂ)
    (Λ : Type t) [Fintype Λ] (m : Λ) (E : Λ → Type z) [∀ l, Fintype (E l)]
    (e₀ : E m) (principal : ∀ l, E l → Prop) (weight : ∀ l, E l → ℂ)
    (S : ∀ l, E l → Type w) [∀ l e, Fintype (S l e)]
    (b : Module.Basis (S m e₀) ℂ (geometricAt A F))
    (k : ∀ l e, S l e → A.Index → ℂ) (s : ∀ l e, S l e → ℂ) (φ : A.Index → ℂ)
    (expansion : φ =ᶠ[F] fun x =>
      (∑ d, h d x * τ d) + ∑ l, ∑ e, ∑ r, weight l e * k l e r x * s l e r)
    (shalika : ∀ r, k m e₀ r =ᶠ[F] fun x => Ordinary.Local.shalikaCoord b hg x r)
    (maximal_unstable : maximal → unstable)
    (noncentral_germ : ¬central → ∀ d, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0)
    (elliptic_germ : central → ∀ d ∈ ell, ¬(maximal ∧ d ∈ stable) → h d =ᶠ[F] 0)
    (parabolic_coeff : central → ∀ d ∉ ell, τ d = 0)
    (stable_coeff : unstable → ∀ d ∈ stable, τ d = 0)
    (principal_maximal : ∀ l, l ≠ m → ∀ e, principal l e → maximal)
    (nonprincipal_coeff : ∀ l, l ≠ m → ∀ e, ¬principal l e → ∀ r, s l e r = 0)
    (principal_coeff : ∀ l, l ≠ m → ∀ e, principal l e → unstable → ∀ r, s l e r = 0)
    (unique_datum : ∀ e : E m, e = e₀) (weight_one : weight m e₀ = 1) :
    φ =ᶠ[F] fun x => singularForm b (s m e₀) (germAt hg x) :=
  expansion.trans ((hC A.Index F D central maximal unstable ell stable h τ Λ m E e₀ principal
    weight S k s maximal_unstable noncentral_germ elliptic_germ parabolic_coeff stable_coeff
    principal_maximal nonprincipal_coeff principal_coeff unique_datum weight_one).trans
    (eventuallyEq_singularForm_germAt b hg (k m e₀) shalika (s m e₀)))

end Langlands.Stabilization.Geometric

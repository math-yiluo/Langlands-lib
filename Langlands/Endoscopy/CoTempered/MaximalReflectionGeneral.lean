import Langlands.Endoscopy.CoTempered.MaximalReflection

/-! # The maximal reflection at the unitary parameter, for an arbitrary normalizer

The statement `MaximalReflectionStatement` normalizes the Weyl integral by the scalar
of a classical maximal step, whose L-factors are finite at `1`. This file states the
same regularity and invertibility for the Weyl integral divided by an arbitrary scalar
function `r`, which covers normalizers built from L-factors with a pole at `1`. See the
paired Markdown.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MaximalReflectionGeneral
open Filter _root_.Topology MeasureTheory
open Langlands.Endoscopy.GenericIntertwining
open Langlands.Endoscopy.CoTempered.MaximalReflection

universe u v

/-- AGIKMS Theorem 6.5.1, Step 4, maximal case, for an arbitrary scalar normalizer:
if `R(s) = r(s)⁻¹ J(s)` on an open region, with `J(s)` the Weyl integral for the Tits
representative, is continued in `s`, and Arthur's normalization `e(s) R(s)` and a
reverse operator `R'(s)` are (a) inverse to each other near `0` and (b) adjoint on the
punctured imaginary axis, then `R` and `R'` are regular at `0`, `R(0)` is bijective with
inverse `e(0) R'(0)`, and `e(0) R(0)` preserves the pairing of the compact model. -/
def MaximalReflectionGeneralStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G)
    (ls ε : G) (hw : ∀ g : G, g ∈ D.M ↔ ls * ε * g * (ls * ε)⁻¹ ∈ D.M)
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    [MeasurableSpace (titsLift D ls ε hw).domain] (μ : Measure (titsLift D ls ε hw).domain)
    (r : ℂ → ℂ) (e : ℂ → ℂ) (S A : Set ℂ)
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
    Normalized K (titsLift D ls ε hw) π μ r R S A →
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

end Langlands.Endoscopy.CoTempered.MaximalReflectionGeneral

import Langlands.Endoscopy.GenericIntertwining.Jacquet
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient

/-! # The Whittaker equations and specialization on induced sections

AGIKMS Theorem 1.8.1 and the reduction by the local coefficient of §2.1.
The analytic inputs to specialization are explicit. In particular a product
limit is used even when neither factor can be evaluated separately at zero.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped Topology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D E F : Parabolic G} {U : Subgroup G} {χ : U →* ℂˣ}

/-- The nonexceptional equality in Theorem 1.8.1(1) for `E = D`, and the
one in (2) for `E = θD`. The two sides are linear forms on `D.sections π`. -/
def Lift.WhittakerEquation (w : Lift D E) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (E.ind (w.act π)))
    (Ω : Whittaker.functionals U χ (D.ind π))
    (Ωw : Whittaker.functionals U χ (E.ind (w.act π))) : Prop :=
  Ωw.val.comp R.toLinearMap = Ω.val

/-- The exceptional equality in Theorem 1.8.1(1). `F` is the parabolic
obtained by conjugation with `ε`. -/
def Lift.ExceptionalEquation (w : Lift D D) (ε : Conjugator D F)
    (π : Representation ℂ D.M V) (R : (D.ind π).IntertwiningMap (D.ind (w.act π)))
    (Ωε : Whittaker.functionals U χ (F.ind (ε.toLift.act π)))
    (Ωw : Whittaker.functionals U χ (D.ind (w.act π))) : Prop :=
  Ωw.val.comp R.toLinearMap = Ωε.val.comp (ε.left π).toIntertwiningMap.toLinearMap

/-- An operator comparison along a line. `Λ` is the source functional,
possibly composed with left translation. The coefficient equation is only
required around `s`. `J` and `R` may have arbitrary placeholder values away
from the loci used in the hypotheses. -/
structure Lift.Comparison (w : Lift D E) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z))))
    (Λ : ∀ z, Module.Dual ℂ (D.sections (π z)))
    (Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z))))
    (C r : ℂ → ℂ) (s : ℂ) (S : Set ℂ) : Prop where
  start : s ∈ S
  coefficient : ∀ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z),
    C z * (Ωw z).val (J z f) = Λ z f
  meroC : MeromorphicOn C S
  meroJ : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    MeromorphicOn (fun z => (Ωw z).val (J z (f z))) S
  normalization : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = r z • R z f
  regular : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    ContinuousAt (fun z => (Ωw z).val (R z (f z))) 0

variable {K : Subgroup G} {π : ℂ → Representation ℂ D.M V}
    {C r : ℂ → ℂ} {s : ℂ} {S A : Set ℂ}

namespace Lift.Comparison

variable {w : Lift D E}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    {Λ : ∀ z, Module.Dual ℂ (D.sections (π z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z)))}

/-- Specialize the coefficient equation on a single flat section. -/
theorem eval (h : w.Comparison K π J R Λ Ωw C r s S)
    (hc : IsPreconnected S) (hz : 0 ∈ S)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 1))
    {f : ∀ z, D.sections (π z)} (hf : Flat D K π f)
    (ha : AnalyticOnNhd ℂ (fun z => Λ z (f z)) S) :
    (Ωw 0).val (R 0 (f 0)) = Λ 0 (f 0) := by
  have hg : LocalCoefficientGerm C (fun z => Λ z (f z))
      (fun z => (Ωw z).val (J z (f z))) s := by
    filter_upwards [h.coefficient] with z hcoef
    exact hcoef (f z)
  have h₀ := hg.continueOn hc h.start hz h.meroC ha.meromorphicOn (h.meroJ f hf)
  apply h₀.specialize_one _ hp (ha 0 hz).continuousAt (h.regular f hf)
  filter_upwards [h.normalization] with z hz'
  simp only [Pi.mul_apply, hz', map_smul, smul_eq_mul]

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ V}

/-- The same specialization gives equality on the entire induced space
when the source functional comes from Jacquet continuation. -/
theorem whittaker {Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))}
    (h : w.Comparison K π J R (fun z => (Ω z).val) Ωw C r s S)
    (hΩ : c.Continues χ D K π ω Ω S A)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    w.WhittakerEquation (π 0) (R 0) (Ω 0) (Ωw 0) := by
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := hΩ.lifts f₀
  exact h.eval hΩ.connected hΩ.zero hp hf (hΩ.analytic f hf)

/-- For the translated source lift a section on the conjugate model, then
pull it back by `L(ε)⁻¹`. Membership of `ε` in `K` ensures flatness. -/
theorem exceptional {w : Lift D D} {ε : Conjugator D F}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w.act (π z)))}
    {Ωw : ∀ z, Whittaker.functionals U χ (D.ind (w.act (π z)))}
    {Ωε : ∀ z, Whittaker.functionals U χ (F.ind (ε.toLift.act (π z)))}
    (h : w.Comparison K π J R
      (fun z => (Ωε z).val.comp (ε.left (π z)).toIntertwiningMap.toLinearMap) Ωw C r s S)
    (hε : ε.rep ∈ K)
    (hΩ : c.Continues χ F K (fun z => ε.toLift.act (π z)) ω Ωε S A)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    w.ExceptionalEquation ε (π 0) (R 0) (Ωε 0) (Ωw 0) := by
  apply LinearMap.ext
  intro f₀
  obtain ⟨g, hg, hg₀⟩ := hΩ.lifts (ε.left (π 0) f₀)
  let f : ∀ z, D.sections (π z) := fun z => (ε.left (π z)).symm (g z)
  have hfg (z : ℂ) : ε.left (π z) (f z) = g z := (ε.left (π z)).apply_symm_apply _
  have hf₀ : f 0 = f₀ := (ε.left (π 0)).injective ((hfg 0).trans hg₀)
  have hf : Flat D K π f := by
    intro z k hk
    have hflat := hg z (ε.rep * k) (K.mul_mem hε hk)
    rw [← hfg z, ← hfg 0, Conjugator.left_eval, Conjugator.left_eval, inv_mul_cancel_left] at hflat
    exact hflat
  rw [← hf₀]
  apply h.eval hΩ.connected hΩ.zero hp hf
  change AnalyticOnNhd ℂ (fun z => (Ωε z).val (ε.left (π z) (f z))) S
  simp only [hfg]
  exact hΩ.analytic g hg

end Lift.Comparison

end Langlands.Endoscopy.GenericIntertwining

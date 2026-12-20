import Langlands.Endoscopy.GenericIntertwining.SpectralStep
import Langlands.Endoscopy.ArthurGamma

/-! # Rank-one field constants and Arthur normalization along a line -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter
open scoped Topology

universe u v

/-- Labels of the fields of a rank-one simply connected cover. In the
unitary case `base` denotes the intermediate field and `top` its quadratic extension. -/
inductive RankOneFields (κ : Type u) where
  | sl (base : κ)
  | su (base top : κ)

variable {κ : Type u} {ι : Type v}

/-- Evaluate a reduced root contribution using extension constants over the ground field. -/
def RankOneFields.factor (lam : κ → ℂˣ) : RankOneFields κ → ℂˣ
  | .sl k => lam k
  | .su k e => lam e ^ 2 * (lam k)⁻¹

/-- Inversion fields and the adjoint factors along a parameter line. The
first argument of `L` and `epsilon` is the twist, the second the factor variable. -/
structure ArthurLine (κ : Type u) where
  roots : List (RankOneFields κ)
  L : ℂ → ℂ → ℂ
  epsilon : ℂ → ℂ → ℂ

namespace ArthurLine

def weyl (x : ArthurLine κ) (lam : κ → ℂˣ) : ℂˣ :=
  (x.roots.map (RankOneFields.factor lam)).prod

def scalar (x : ArthurLine κ) (lam : κ → ℂˣ) (z : ℂ) : ℂ :=
  (x.weyl lam : ℂ) / LocalFactor.arthurGamma (x.L z) (x.epsilon z) 0

variable {x y : ArthurLine κ} {l : List ι} {p : ι → ArthurLine κ}

/-- Only the factor evaluations used in the modified gamma factor are required. -/
structure Decomposes (x : ArthurLine κ) (l : List ι) (p : ι → ArthurLine κ) : Prop where
  roots : x.roots.Perm (l.flatMap (fun i => (p i).roots))
  L₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 0 = (l.map (fun i => (p i).L z 0)).prod
  L₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 1 = (l.map (fun i => (p i).L z 1)).prod
  eps : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.epsilon z 0 = (l.map (fun i => (p i).epsilon z 0)).prod

theorem Decomposes.weyl (h : x.Decomposes l p) (lam : κ → ℂˣ) :
    x.weyl lam = (l.map (fun i => (p i).weyl lam)).prod := by
  refine ((h.roots.map (RankOneFields.factor lam)).prod_eq).trans ?_
  clear h
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
    rfl

private theorem scalar_prod (l : List ι) (a b e : ι → ℂ) (c : ι → ℂˣ) :
    (↑(l.map c).prod : ℂ) / ((l.map e).prod * (l.map b).prod / (l.map a).prod) =
      (l.map fun i => (c i : ℂ) / (e i * b i / a i)).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul]
    rw [← ih, div_mul_div_comm, div_mul_div_comm, mul_mul_mul_comm (e i)]

/-- The ordered product formula, without requiring nonvanishing at the centre. -/
theorem Decomposes.scalar (h : x.Decomposes l p) (lam : κ → ℂˣ) :
    x.scalar lam =ᶠ[𝓝[≠] 0] fun z => (l.map fun i => (p i).scalar lam z).prod := by
  filter_upwards [h.L₀, h.L₁, h.eps] with z ha hb he
  simp only [ArthurLine.scalar, LocalFactor.arthurGamma, add_zero, h.weyl lam, ha, hb, he]
  exact scalar_prod l _ _ _ _

/-- The scalar is unchanged by permuting the root data and transporting the
three factor evaluations, as in translation by a component representative. -/
theorem scalar_congr (lam : κ → ℂˣ) (hr : x.roots.Perm y.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 0 = y.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 1 = y.L z 1)
    (hε : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.epsilon z 0 = y.epsilon z 0) :
    x.scalar lam =ᶠ[𝓝[≠] 0] y.scalar lam := by
  filter_upwards [h₀,h₁,hε] with z a b e
  have hw : x.weyl lam = y.weyl lam := (hr.map _).prod_eq
  simp only [scalar, LocalFactor.arthurGamma, add_zero, a, b, e, hw]

/-- The same nonzero constant can be removed from the Weyl factor and the
induced epsilon factor. This is useful for a pair over an extension. -/
structure Matches (x : ArthurLine κ) (lam : κ → ℂˣ) (s : SpectralStep) (c : ℂˣ) : Prop where
  weyl : x.weyl lam = c * s.lambda
  L₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 0 = (s.base z)⁻¹
  L₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.L z 1 = (s.plus z)⁻¹
  eps : ∀ᶠ z in 𝓝[≠] (0 : ℂ), x.epsilon z 0 = (c : ℂ) * (s.epsilon.val z : ℂ)

theorem Matches.scalar {lam : κ → ℂˣ} {s : SpectralStep} {c : ℂˣ}
    (h : x.Matches lam s c) : x.scalar lam =ᶠ[𝓝[≠] 0] s.normalizer := by
  filter_upwards [h.L₀, h.L₁, h.eps] with z ha hb he
  simp only [ArthurLine.scalar, LocalFactor.arthurGamma, add_zero, h.weyl, Units.val_mul,
    ha, hb, he, SpectralStep.normalizer, div_eq_mul_inv, inv_inv, mul_inv_rev]
  conv_rhs => rw [← one_mul (_ * _), ← mul_inv_cancel₀ (Units.ne_zero c)]
  ring

/-- Identify the entire normalizing scalar from the independent comparisons
for each step of a reduced expression. -/
theorem Decomposes.normalizer (h : x.Decomposes l p) {lam : κ → ℂˣ}
    {s : ι → SpectralStep} {c : ι → ℂˣ} (hm : ∀ i ∈ l, (p i).Matches lam (s i) (c i)) :
    x.scalar lam =ᶠ[𝓝[≠] 0] (SpectralStep.product (l.map s)).normalizer := by
  refine (h.scalar lam).trans ?_
  clear h
  induction l with
  | nil =>
    filter_upwards with z
    simp [SpectralStep.normalizer_product]
  | cons i l ih =>
    filter_upwards [(hm i List.mem_cons_self).scalar,
      ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))] with z hi hl
    simp only [List.map_cons, List.prod_cons, hi, hl, SpectralStep.normalizer_product,
      List.map_map, Function.comp_def]

end ArthurLine

namespace SpectralStep

/-- The expression inverted in the normalization is nonzero on a punctured
neighborhood. The value of `base` at zero is unrestricted. -/
theorem normalizer_ne (s : SpectralStep) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s.normalizer z ≠ 0 := by
  have hp := s.plus_entire.continuous.continuousAt.eventually_ne s.plus_ne
  filter_upwards [s.base_ne, hp.filter_mono nhdsWithin_le_nhds] with z hb hz
  exact div_ne_zero (mul_ne_zero (Units.ne_zero _) hz) (mul_ne_zero (Units.ne_zero _) hb)

theorem extendsAtZero (s : SpectralStep) {r : ℂ → ℂ} (h : r =ᶠ[𝓝[≠] 0] s.normalizer) :
    LocalFactor.ExtendsAtZero (s.coefficient * r) s.ratio :=
  ⟨_, s.analytic_ratio, rfl, ((EventuallyEq.refl _ s.coefficient).mul h).trans s.cancel⟩

end SpectralStep
end Langlands.Endoscopy.GenericIntertwining

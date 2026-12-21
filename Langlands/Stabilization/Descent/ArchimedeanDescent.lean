import Langlands.Stabilization.Descent.TripletDescent
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # Finite splitting and archimedean limits in the vanishing argument -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Local.Weighted Filter Topology Classical

/-- Split component spaces and fixed centres used for a stable descent factor. -/
structure StableSplitting where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  aG : Submodule ℝ E
  aR : Submodule ℝ E
  aM : Submodule ℝ E
  aL : Submodule ℝ E
  H : Type
  [group : Group H]
  ZG : Subgroup H
  ZM : Subgroup H
  ZL : Subgroup H

attribute [instance] StableSplitting.norm StableSplitting.inner StableSplitting.finite
  StableSplitting.group

/-- The stable factor with Euclidean measures and the central index. -/
def StableSplitting.factor (d : StableSplitting) : ℂ :=
  (descentE d.aG d.aR d.aM d.aL d.ZG d.ZM d.ZL : ℂ)

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]

/-- A product expansion for one fixed endoscopic Levi as in MW VI.6.9.
The local sum at a place tends to the corresponding orbital term. `phase`
records the correction for gluing the translations. -/
structure ArchimedeanExpansion (s : LeviSeries F W) (V : Type*) [Fintype V] where
  L : s.Fixed → Type
  [finiteL : ∀ x, Fintype (L x)]
  R : V → Type
  [finiteR : ∀ v, Fintype (R v)]
  centre : ∀ v, R v → Subgroup (torusFixed s.θ)
  splitting : ∀ x, L x → StableSplitting
  orbital : ∀ x, L x → V → ℂ
  phase : s.Fixed → V → ℝ → ℂ
  continuous : ∀ x v, ContinuousAt (phase x v) 0
  at_zero : ∀ x v, phase x v 0 = 1
  term : ∀ x, L x → ∀ v, ℕ → R v → ℂ
  approximation : ∀ x l v,
    Tendsto (fun n => ∑ r, term x l v n r) atTop (𝓝 (orbital x l v))

attribute [instance] ArchimedeanExpansion.finiteL ArchimedeanExpansion.finiteR

namespace ArchimedeanExpansion

variable {s : LeviSeries F W} {V : Type*} [Fintype V] (a : ArchimedeanExpansion s V)

/-- The families of intermediate local Levi indices. -/
abbrev Family := ∀ v, a.R v

/-- Intersection of local centres in the fixed relative torus. -/
def common (r : a.Family) : Subgroup (torusFixed s.θ) := ⨅ v, a.centre v (r v)

/-- Group the global parameter lifts according to their class modulo the intersection. -/
def label (r : a.Family) (x : s.Fixed) : torusFixed s.θ ⧸ a.common r :=
  QuotientGroup.mk x.val

/-- Local products corrected by the gluing characters along the ray. -/
def translated (r : a.Family) (n : ℕ) (x : s.Fixed) (l : a.L x) : ℂ :=
  ∏ v, a.phase x v (1 / (n : ℝ)) * a.term x l v n (r v)

variable [Fintype s.Fixed]

/-- The unprimed inner sum of VI.6.6 (2) after stable splitting. -/
def value : ℂ :=
  ∑ x : s.Fixed, (iLevi (s.D (s.project x)) s.E : ℂ) *
    ∑ l, (a.splitting x l).factor * ∏ v, a.orbital x l v

/-- The sum with the intermediate families and translated distributions in VI.6.9 (6). -/
def approximant [DecidableEq V] (n : ℕ) : ℂ :=
  ∑ x : s.Fixed, (iLevi (s.D (s.project x)) s.E : ℂ) *
    ∑ r : a.Family, ∑ l, (a.splitting x l).factor * a.translated r n x l

/-- The auxiliary sum for one family and one parameter coset. -/
def auxiliary (r : a.Family) (t : torusFixed s.θ ⧸ a.common r)
    (b : ∀ x, a.L x → ℂ) : ℂ :=
  ∑ x : s.Fixed with a.label r x = t, (iLevi (s.D (s.project x)) s.E : ℂ) *
    ∑ l, (a.splitting x l).factor * b x l

/-- The test functions in VI.6.9 (3), specialized to an intermediate family.
The regular orbital forms detect vanishing on the given distribution, and
the regular auxiliary sums vanish as in VI.6.8. -/
def RegularReduction (r : a.Family) (t : torusFixed s.θ ⧸ a.common r) (n : ℕ) : Prop :=
  ∃ (T : Type*) (_ : AddCommGroup T) (_ : Module ℂ T) (δ : T →ₗ[ℂ] ℂ)
    (regular : Set (T →ₗ[ℂ] ℂ)) (φ : ∀ x, a.L x → T),
    (∀ x, a.label r x = t → ∀ l, δ (φ x l) = a.translated r n x l) ∧
    (∀ u, (∀ ν ∈ regular, ν u = 0) → δ u = 0) ∧
    ∀ ν ∈ regular, a.auxiliary r t (fun x l => ν (φ x l)) = 0

end ArchimedeanExpansion

universe u v w

/-- MW VI.6.9, from local limits and regular orbital vanishing to vanishing
of the weighted inner sum. Only cosets reached by fixed lifts are needed. -/
def ArchimedeanDescentStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type u} [Group W] [TopologicalSpace W]
    {s : LeviSeries F W} [Fintype s.Fixed] {V : Type v} [Fintype V] [DecidableEq V]
    (a : ArchimedeanExpansion s V),
    Tendsto a.approximant atTop (𝓝 a.value) ∧
    ((∀ r (x : s.Fixed), ∀ᶠ n in atTop,
      ArchimedeanExpansion.RegularReduction.{u,v,w} a r (a.label r x) n) →
      (∀ᶠ n in atTop, a.approximant n = 0) ∧ a.value = 0)

end Langlands.Stabilization.Descent
